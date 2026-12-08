import RefuteBox

namespace BurningVerified.Symbolic.Refute

def Unsat (rs : List Row) : Prop := ∀ v : ℕ → ℤ, ¬∀ r∈rs,r.holds v

theorem unsat_cons {rs : List Row} (H : Unsat rs) (r : Row) : Unsat (r::rs) :=
  fun v L => H v (fun a A => L a (List.mem_cons_of_mem r A))

theorem scoped_cons {w : ℕ} {rs : List Row} (H : wellScoped w rs) (r : Row)
    (R : ∀ t∈r.terms,t.1<w) : wellScoped w (r::rs) := by
  intro s S
  rcases List.mem_cons.mp S with rfl|S
  · exact R
  · exact H s S

def fixed (rs : List Row) (j : ℕ) : Prop :=
  ∃ v : ℤ, lowerRow j v∈rs ∧ upperRow j v∈rs

def interval (rs : List Row) (j : ℕ) : Prop :=
  ∃ l u : ℤ, l≤u ∧ lowerRow j l∈rs ∧ upperRow j u∈rs

theorem fixed_cons {rs : List Row} {i : ℕ} (H : fixed rs i) (r : Row) :
    fixed (r::rs) i := by
  obtain ⟨v,L,U⟩ := H
  exact ⟨v,List.mem_cons_of_mem r L,List.mem_cons_of_mem r U⟩

theorem interval_cons {rs : List Row} {i : ℕ} (H : interval rs i) (r : Row) :
    interval (r::rs) i := by
  obtain ⟨l,u,P,L,U⟩ := H
  exact ⟨l,u,P,List.mem_cons_of_mem r L,List.mem_cons_of_mem r U⟩

theorem fixed_pin (rs : List Row) (j : ℕ) (P : fixed rs j) :
    ∃ pin : Pin, rs[pin.lower]?=some (lowerRow j pin.value) ∧
      rs[pin.upper]?=some (upperRow j pin.value) := by
  obtain ⟨v,L,U⟩ := P
  obtain ⟨l,L⟩ := List.mem_iff_getElem?.mp L
  obtain ⟨u,U⟩ := List.mem_iff_getElem?.mp U
  exact ⟨⟨v,l,u⟩,L,U⟩

theorem fixed_complete (w : ℕ) (rs : List Row) (W : wellScoped w rs)
    (H : Unsat rs) (F : ∀ j < w,fixed rs j) : ∃ p, checkTree w rs p=true := by
  classical
  let getPin (j : Fin w) : Pin := (fixed_pin rs j (F j j.isLt)).choose
  have Q (j : Fin w) := (fixed_pin rs j (F j j.isLt)).choose_spec
  let pins := List.ofFn getPin
  have Len : pins.length=w := List.length_ofFn
  have PinH (j : ℕ) (J : j<w) : pinOK rs pins j=true := by
    apply (pinOK_exact rs pins j).mpr
    refine ⟨getPin ⟨j,J⟩,?_ ,Q ⟨j,J⟩⟩
    simp [pins,J]
  have N : ∃ r∈rs, r.rhs<dot (pinsValue pins) r.terms := by
    by_contra! I
    apply H (pinsValue pins)
    exact I
  obtain ⟨r,R,Z⟩ := N
  obtain ⟨idx,I⟩ := List.mem_iff_getElem?.mp R
  refine ⟨.point idx pins,?_⟩
  simp only [checkTree,checkPoint,I,Bool.and_eq_true,decide_eq_true_eq,Len,true_and]
  refine ⟨⟨List.all_eq_true.mpr (fun j J => PinH j (List.mem_range.mp J)),
    List.all_eq_true.mpr (fun t T => decide_eq_true (W r R t T))⟩,Z⟩

/-- A finite box refutation is a structural induction, not a regression:
    zero remaining columns is a fixed point; otherwise partition one
    integral interval, exhaust its left endpoint, and recurse. -/
theorem boxAux (w n i : ℕ) (E : i+n=w) (rs : List Row)
    (W : wellScoped w rs) (H : Unsat rs)
    (F : ∀ j < i,fixed rs j)
    (B : ∀ j, i≤j → j<w → interval rs j) : ∃ p, checkTree w rs p=true := by
  induction n generalizing i rs with
  | zero => exact fixed_complete w rs W H (fun j J => F j (by omega))
  | succ n ih =>
    have IW : i<w := by omega
    have S (d : ℕ) (lo : ℤ) (S : List Row)
        (W : wellScoped w S) (H : Unsat S) (F : ∀ j < i,fixed S j)
        (B : ∀ j, i+1≤j → j<w → interval S j)
        (L : lowerRow i lo∈S) (U : upperRow i (lo+(d:ℤ))∈S) :
        ∃ p, checkTree w S p=true := by
      induction d generalizing S lo with
      | zero =>
        apply ih (i+1) (by omega) S W H _ B
        intro j J
        by_cases K : j < i
        · exact F j K
        · have X : j=i := by omega
          subst j
          exact ⟨lo,L,by simpa using U⟩
      | succ d id =>
        let l := upperRow i lo
        let r := lowerRow i (lo+1)
        have WL : wellScoped w (l::S) := scoped_cons W _ (by simp [l,upperRow,IW])
        have WR : wellScoped w (r::S) := scoped_cons W _ (by simp [r,lowerRow,IW])
        have FL : ∀ j < i+1, fixed (l::S) j := by
          intro j J
          by_cases K : j < i
          · exact fixed_cons (F j K) l
          · have X : j=i := by omega
            subst j
            exact ⟨lo,List.mem_cons_of_mem l L,by simp [l]⟩
        obtain ⟨p,P⟩ := ih (i+1) (by omega) (l::S) WL (unsat_cons H l) FL
          (fun j J K => interval_cons (B j J K) l)
        have UR : upperRow i (lo+1+(d:ℤ))∈r::S := by
          have Eq : lo+1+(d:ℤ)=lo+((d+1:ℕ):ℤ) := by omega
          rw [Eq]
          exact List.mem_cons_of_mem r U
        obtain ⟨q,Q⟩ := id (lo+1) (r::S) WR (unsat_cons H r)
          (fun j J => fixed_cons (F j J) r) (fun j J K => interval_cons (B j J K) r)
          (by simp [r]) UR
        refine ⟨.split [(i,1)] lo p q,?_⟩
        have Y : high [(i,1)] lo=r := by simp [high,scale,r,lowerRow]
        have Z : low [(i,1)] lo=l := rfl
        simp [checkTree,IW,Y,Z,P,Q]
    obtain ⟨l,u,LU,L,U⟩ := B i (by omega) IW
    have T : l+(((u-l).toNat:ℕ):ℤ)=u := by omega
    exact S (u-l).toNat l rs W H F (fun j J K => B j (by omega) K) L (by rwa [T])

theorem box_refutable (w : ℕ) (rs : List Row) (W : wellScoped w rs)
    (H : Unsat rs) (B : ∀ j < w, interval rs j) : ∃ p, checkTree w rs p=true :=
  boxAux w w 0 (by simp) rs W H (by simp) (fun j _ J => B j J)

theorem valuation_restrict (w : ℕ) (v : ℕ → ℤ) (i : ℕ) (I : i<w) :
    modelVal (List.ofFn fun j : Fin w => v j.val) i=v i := by
  simp [modelVal,I]

theorem unsat_of_no_list (A : Numbered) (W : wellScoped A.width A.rows)
    (H : ¬∃ xs, Symbolic.check A xs=true) : Unsat A.rows := by
  intro v V
  let ss := List.ofFn fun j : Fin A.width => v j.val
  apply H
  refine ⟨ss,(Symbolic.check_iff _ _).mpr ⟨List.length_ofFn,?_⟩⟩
  intro r R
  change dot (modelVal ss) r.terms ≤ r.rhs
  rw [dot_congr_terms r.terms (modelVal ss) v (fun t T => valuation_restrict A.width v t.1 (W _ R _ T))]
  exact V r R

theorem addBox_interval (A : Numbered) (B : ℕ → ℕ) (j : ℕ) (J : j<A.width) :
    interval (addBox A B).rows j := by
  have X (r : Row) (R : r∈[lowerRow j (-(B j:ℤ)),upperRow j (B j)]) :
      r∈(addBox A B).rows :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr J,R⟩)
  exact ⟨-(B j:ℤ),B j,by omega,X _ (by simp),X _ (by simp)⟩

theorem checkNumbered_complete_bounded (A : Numbered) (W : wellScoped A.width A.rows)
    (B : ∀ j < A.width, interval A.rows j) (N : ¬∃ xs, Symbolic.check A xs=true) :
    ∃ p, checkNumbered A p=true := by
  obtain ⟨p,P⟩ := box_refutable A.width A.rows W (unsat_of_no_list A W N) B
  refine ⟨p,?_⟩
  simp only [checkNumbered,Bool.and_eq_true,P,and_true]
  exact List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr (fun t T => decide_eq_true (W _ R _ T)))

theorem scan_complete {α : Type*} (f : α → Numbered) (cs : List α)
    (H : ∀ c∈cs,∃ p, checkNumbered (f c) p=true) : ∃ ps, scan f cs ps=true := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨p,P⟩ := H c (by simp)
    obtain ⟨ps,T⟩ := ih (fun a A => H a (List.mem_cons_of_mem _ A))
    exact ⟨p::ps,by simp [scan,P,T]⟩

set_option maxHeartbeats 1000000 in
theorem checkBoxed_iff (P : HistoryIO.GraphInput) :
    (∃ ps, checkBoxed P ps=true) ↔ ¬∃ M, P.accept M=true := by
  constructor
  · rintro ⟨ps,Pf⟩
    exact checkBoxed_sound P ps Pf
  · intro N
    unfold checkBoxed
    apply scan_complete
    intro c C
    apply checkNumbered_complete_bounded (boxCase P.net P.m c) (boxCase_scoped P.net P.m c)
      (addBox_interval (Compact.caseNumbered P.net P.m c) (columnBound P.net P.m c))
    intro S
    apply N
    exact (boxedSystems_iff P).mp ⟨_,List.mem_map.mpr ⟨c,C,rfl⟩,S⟩

#print axioms box_refutable
#print axioms checkNumbered_complete_bounded
#print axioms checkBoxed_iff
end BurningVerified.Symbolic.Refute
