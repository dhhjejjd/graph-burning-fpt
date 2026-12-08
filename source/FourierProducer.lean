import FourierOrderedField
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.Refute.Fourier

/-- Uncapped reference producer. Distinct from the bounded runtime accelerator. -/
structure Origin where
  row : Row
  use : List Use

def Origin.Valid (base : List Row) (p : Origin) : Prop :=
  ∃ r, combine base p.use=some r ∧ r.rhs=p.row.rhs ∧
    ∀ v,dot v r.terms=dot v p.row.terms

def Origin.strip (j : ℕ) (p : Origin) : Origin :=
  ⟨Fourier.strip j p.row,p.use⟩

def Origin.join (j : ℕ) (p n : Origin) : Origin :=
  ⟨combineSigned j p.row n.row,
    multUses (-coeff j n.row.terms).toNat p.use ++ multUses (coeff j p.row.terms).toNat n.use⟩

def initial (rs : List Row) : List Origin :=
  (rs.zipIdx).map (fun (r,i) => ⟨r,[(i,1)]⟩)

theorem initial_rows (rs : List Row) : (initial rs).map Origin.row=rs := by
  simpa only [initial,List.map_map,Function.comp_def] using List.zipIdx_map_fst 0 rs

theorem initial_valid (rs : List Row) (p : Origin) (T : p∈initial rs) : p.Valid rs := by
  obtain ⟨⟨r,i⟩,R,rfl⟩ := List.mem_map.mp T
  have J := List.mem_zipIdx R
  have K : rs[i]?=some r := by
    have E : i<rs.length := by omega
    simpa [List.getElem?_eq_getElem E] using J.2.2.symm
  refine ⟨plusScaled 1 r ⟨[],0⟩,by simp [combine,K],by simp [plusScaled],?_⟩
  intro v
  change dot v (scale 1 r.terms++[])=dot v r.terms
  rw [List.append_nil,dot_scale]
  simp

theorem Origin.strip_valid {rs : List Row} {p : Origin} (P : p.Valid rs)
    (j : ℕ) (Z : coeff j p.row.terms=0) : (p.strip j).Valid rs := by
  obtain ⟨r,E,D,J⟩ := P
  refine ⟨r,E,D,fun v=>?_⟩
  rw [J v]
  have H := lin_decompose (fun i => (v i:ℚ)) j p.row.terms
  rw [Z] at H
  simp only [Int.cast_zero,zero_mul,zero_add,lin_int] at H
  exact_mod_cast H

theorem Origin.join_valid {rs : List Row} {p n : Origin}
    (P : p.Valid rs) (N : n.Valid rs) (j : ℕ)
    (a : 0<coeff j p.row.terms) (b : coeff j n.row.terms<0) :
    (p.join j n).Valid rs := by
  obtain ⟨A,U,R,L⟩ := P
  obtain ⟨B,V,S,M⟩ := N
  let x := (-coeff j n.row.terms).toNat
  let y := (coeff j p.row.terms).toNat
  have X : (x:ℤ)= -coeff j n.row.terms := Int.toNat_of_nonneg (by omega)
  have Y : (y:ℤ)= coeff j p.row.terms := Int.toNat_of_nonneg (by omega)
  obtain ⟨u,U',D,H⟩ := combine_mult rs p.use x A U
  obtain ⟨v,V',E,J⟩ := combine_mult rs n.use y B V
  obtain ⟨c,C,F,K⟩ := combine_concat rs _ _ u v U' V'
  refine ⟨c,C,?_,fun w => ?_⟩
  · rw [F,D,E,R,S,X,Y]; rfl
  · rw [K w,H w,J w,L w,M w,X,Y]
    simp [Origin.join,combineSigned,dot_append,dot_scale]

def trackedStep (j : ℕ) (ps : List Origin) : List Origin :=
  ((ps.filter (fun p => coeff j p.row.terms=0)) ++
    ((ps.filter (fun p => coeff j p.row.terms>0)).flatMap fun p =>
      (ps.filter (fun n => coeff j n.row.terms<0)).map (p.join j))).map (Origin.strip j)

theorem trackedStep_rows (j : ℕ) (ps : List Origin) :
    (trackedStep j ps).map Origin.row=projectColumn j (ps.map Origin.row) := by
  simp [trackedStep,projectColumn,cutAt,List.map_map,List.map_flatMap,List.flatMap_map,
    List.filter_map,Function.comp_def,Origin.strip,Origin.join]

theorem trackedStep_valid (rs : List Row) (ps : List Origin) (j : ℕ)
    (V : ∀ p∈ps,p.Valid rs) : ∀ p∈trackedStep j ps,p.Valid rs := by
  intro p P
  unfold trackedStep at P
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp P
  rcases List.mem_append.mp S with S|S
  · obtain ⟨R,Z⟩ := List.mem_filter.mp S
    exact Origin.strip_valid (V s R) j (of_decide_eq_true Z)
  · obtain ⟨p,Hp,M⟩ := List.mem_flatMap.mp S
    obtain ⟨n,Hn,rfl⟩ := List.mem_map.mp M
    obtain ⟨P,a⟩ := List.mem_filter.mp Hp
    obtain ⟨N,b⟩ := List.mem_filter.mp Hn
    exact Origin.strip_valid (Origin.join_valid (V p P) (V n N) j
      (of_decide_eq_true a) (of_decide_eq_true b)) j (cancel_coeff j _ _)

def tracked : List ℕ → List Origin → List Origin
  | [],ps => ps
  | j::js,ps => tracked js (trackedStep j ps)

theorem tracked_rows (js : List ℕ) (ps : List Origin) :
    (tracked js ps).map Origin.row=eliminate js (ps.map Origin.row) := by
  induction js generalizing ps with
  | nil => rfl
  | cons j js ih => rw [tracked,ih,trackedStep_rows,eliminate]

theorem tracked_valid (rs : List Row) (js : List ℕ) (ps : List Origin)
    (V : ∀ p∈ps,p.Valid rs) : ∀ p∈tracked js ps,p.Valid rs := by
  induction js generalizing ps with
  | nil => exact V
  | cons j js ih => exact ih _ (trackedStep_valid rs ps j V)

def completeProducer (A : Numbered) : Option Proof :=
  ((tracked (List.range A.width) (initial A.rows)).find? (fun p => p.row.rhs<0)).map
    (fun p => .close p.use)

theorem completeProducer_sound (A : Numbered) (S : wellScoped A.width A.rows)
    (p : Proof) (P : completeProducer A=some p) : checkNumbered A p=true := by
  obtain ⟨t,T,rfl⟩ := Option.map_eq_some_iff.mp P
  have M := List.mem_of_find?_eq_some T
  have D₀ := @List.find?_some Origin (fun p => decide (p.row.rhs<0)) t _ T
  have N : t.row.rhs<0 := of_decide_eq_true D₀
  have F := eliminate_fits (List.range A.width) A.rows
    (fun r R t T => List.mem_range.mpr (S r R t T))
  have Y : t.row∈eliminate (List.range A.width) A.rows := by
    rw [← initial_rows A.rows,← tracked_rows]
    exact List.mem_map.mpr ⟨t,M,rfl⟩
  have Z : t.row.terms=[] := by
    cases E : t.row.terms with
    | nil => rfl
    | cons a as => exact (List.not_mem_nil (F _ Y a (by simp [E]))).elim
  obtain ⟨r,R,E,D⟩ := tracked_valid A.rows _ _ (initial_valid _) t M
  have L := closes_of_constant r (fun v => by rw [D v,Z]; rfl) (E.symm ▸ N)
  simp only [checkNumbered,Bool.and_eq_true,checkTree,R,L,and_true]
  exact List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
    (fun t T => decide_eq_true (S r R t T)))

theorem completeProducer_exact (A : Numbered) (S : wellScoped A.width A.rows) :
    (∃ p,completeProducer A=some p) ↔ ¬RationalFeasible A.rows := by
  constructor
  · rintro ⟨p,P⟩
    unfold completeProducer at P
    obtain ⟨r,R,E⟩ := Option.map_eq_some_iff.mp P
    exact (rational_no_iff_close A S).mpr ⟨r.use,
      completeProducer_sound A S _ (by simp [completeProducer,R])⟩
  · intro N
    cases E : (tracked (List.range A.width) (initial A.rows)).find? (fun p => p.row.rhs<0) with
    | some t => exact ⟨.close t.use,by simp [completeProducer,E]⟩
    | none =>
      exfalso
      apply N
      have W := eliminate_fits (List.range A.width) A.rows
        (fun r R t T => List.mem_range.mpr (S r R t T))
      refine (eliminate_feasible _ _).mp ((empty_fits _ W).mpr ?_)
      intro r R
      rw [← initial_rows A.rows,← tracked_rows] at R
      obtain ⟨o,O,rfl⟩ := List.mem_map.mp R
      exact le_of_not_gt (fun H => List.find?_eq_none.mp E o O (decide_eq_true H))

#print axioms completeProducer_exact
#print axioms completeProducer_sound
end BurningVerified.Symbolic.Refute.Fourier
