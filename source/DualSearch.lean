import DualFrame
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def sides : List (Fin 3 × Bool) :=
  (List.finRange 3).flatMap fun i => [(i,true),(i,false)]

def sideRow (b : Fin 3 × Bool) : Row :=
  if b.2 then lowerRow b.1.val 1 else upperRow b.1.val (-1)

def sideBase (ds : List Q3) (k : ℕ) (b : Fin 3 × Bool) : Numbered :=
  ⟨3,sideRow b::(dualBase ds k).rows⟩

theorem side_scoped (ds : List Q3) (k : ℕ) (b : Fin 3 × Bool) :
    wellScoped 3 (sideBase ds k b).rows := by
  intro r R t T
  rcases List.mem_cons.mp R with rfl|R'
  · rcases b with ⟨i,flag⟩
    cases flag <;> simp [sideRow,lowerRow,upperRow] at T <;> simp [T,i.isLt]
  · exact dual_scoped ds k r R' t T

def Side (x : Fin 3→ℤ) (b : Fin 3 × Bool) : Prop :=
  if b.2 then 1≤x b.1 else x b.1≤ -1

theorem side_holds (b : Fin 3 × Bool) (xs : List ℤ) :
    (sideRow b).holds (modelVal xs) ↔ Side (tuple xs) b := by
  rcases b with ⟨i,v⟩
  cases v
  · exact upperRow_iff _ _ _
  · exact lowerRow_iff _ _ _

theorem side_check (ds : List Q3) (k : ℕ) (b : Fin 3 × Bool) (xs : List ℤ) :
    Symbolic.check (sideBase ds k b) xs=true ↔
      Symbolic.check (dualBase ds k) xs=true ∧ Side (tuple xs) b := by
  rw [Symbolic.check_iff,Symbolic.check_iff]
  change xs.length=3 ∧ (∀ r∈sideRow b::(dualBase ds k).rows,r.holds (modelVal xs)) ↔ _
  simp only [List.forall_mem_cons,side_holds]
  tauto

theorem sides_exact (x : Fin 3→ℤ) : (∃ b∈sides,Side x b) ↔ ∃ i,x i≠0 := by
  constructor
  · rintro ⟨⟨j,b⟩,_,H⟩
    refine ⟨j,?_⟩
    cases b <;> simp [Side] at H <;> omega
  · rintro ⟨i,I⟩
    by_cases P : 1≤x i
    · exact ⟨(i,true),List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩,P⟩
    · exact ⟨(i,false),List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩,
        show x i≤ -1 by omega⟩

def searchSide (ds : List Q3) (k rad : ℕ) (b : Fin 3 × Bool) : Option (Fin 3→ℤ) :=
  match solveWithFourier 10000 (sideBase ds k b) (fun _=>rad) with
  | .model xs => some (tuple xs)
  | .refutation _ => none

theorem searchSide_sound (ds : List Q3) (k rad : ℕ) (b : Fin 3 × Bool)
    (a : Fin 3→ℤ) (H : searchSide ds k rad b=some a) :
    Narrow ds (k:ℚ) (castQ a) ∧ Side a b := by
  unfold searchSide at H
  let A := sideBase ds k b
  let B := fun _ : ℕ=>rad
  have V := solveWithFourier_valid 10000 A B (side_scoped ds k b)
  cases E : solveWithFourier 10000 A B with
  | refutation p =>
    rw [show solveWithFourier 10000 (sideBase ds k b) (fun _=>rad)=.refutation p from E] at H
    contradiction
  | model xs =>
    rw [show solveWithFourier 10000 (sideBase ds k b) (fun _=>rad)=.model xs from E] at H
    simp only [Option.some.injEq] at H
    subst a
    rw [E] at V
    have C := (check_addBox_iff A B xs).mp V
    have D := (side_check ds k b xs).mp C.1
    exact ⟨((dual_check_exact ds k xs).mp D.1).2,D.2⟩

theorem searchSide_total (ds : List Q3) (k rad : ℕ) (b : Fin 3 × Bool)
    (a : Fin 3→ℤ) (H : Narrow ds (k:ℚ) (castQ a)) (J : Side a b)
    (K : ∀ i, |a i|≤(rad:ℤ)) :
    ∃ a',searchSide ds k rad b=some a' := by
  let A := sideBase ds k b
  let B := fun _ : ℕ=>rad
  let xs := tupleList a
  have RT : tuple xs=a := tuple_roundtrip a
  have Check : Symbolic.check (addBox A B) xs=true := by
    apply (check_addBox_iff _ _ _).mpr
    refine ⟨(side_check ds k b xs).mpr ⟨(dual_check_exact ds k xs).mpr ⟨rfl,RT.symm ▸ H⟩,RT.symm ▸ J⟩,?_⟩
    intro i I
    have W := K ⟨i,I⟩
    simp only [abs_le] at W
    have X : modelVal xs i=a ⟨i,I⟩ := congrFun RT ⟨i,I⟩
    exact X.symm ▸ W
  have V := solveWithFourier_valid 10000 A B (side_scoped ds k b)
  cases E : solveWithFourier 10000 A B with
  | model ys => exact ⟨tuple ys,by simp [searchSide,show solveWithFourier 10000 (sideBase ds k b) (fun _=>rad)=.model ys from E]⟩
  | refutation p =>
    rw [E] at V
    exact (checkTree_sound _ _ _ V _ ((Symbolic.check_iff (addBox A B) xs).mp Check).2).elim

/-- A small fast proposal in the full-rank case. If it misses, the proved
    radius search below remains the source of completeness. -/
def smallCoords : List ℤ := [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6]

def smallVectors : List (ℤ × ℤ × ℤ) :=
  smallCoords.flatMap fun x => smallCoords.flatMap fun y => smallCoords.map fun z => (x,y,z)

def toDirection (z : ℤ × ℤ × ℤ) : Fin 3→ℤ := ![z.1,z.2.1,z.2.2]

def smallFind (ds : List Q3) (k : ℕ) : Option (Fin 3→ℤ) :=
  (smallVectors.find? (fun z=>decide (z≠(0,0,0)) &&
    ds.all (fun d=>decide (|dotQ d (castQ (toDirection z))|<(k:ℚ))))).map toDirection

theorem smallFind_sound (ds : List Q3) (k : ℕ) (a : Fin 3→ℤ) (E : smallFind ds k=some a) :
    (∃ i,a i≠0) ∧ Narrow ds (k:ℚ) (castQ a) := by
  obtain ⟨z,Z,rfl⟩ := Option.map_eq_some_iff.mp E
  have J := List.find?_some Z
  simp only [Bool.and_eq_true] at J
  refine ⟨(castQ_nz _).mp ?_,?_⟩
  · intro H
    have A : (z.1:ℚ)=0 := congrArg (fun v : Q3 => v.1) H
    have B : (z.2.1:ℚ)=0 := congrArg (fun v : Q3 => v.2.1) H
    have C : (z.2.2:ℚ)=0 := congrArg (fun v : Q3 => v.2.2) H
    exact (of_decide_eq_true J.1) (Prod.ext (by exact_mod_cast A)
      (Prod.ext (by exact_mod_cast B) (by exact_mod_cast C)))
  · intro d D
    exact of_decide_eq_true (List.all_eq_true.mp J.2 d D)

def findNarrow (ds : List Q3) (k : ℕ) : Option (Fin 3→ℤ) :=
  if k=0 then none else
    match findFrame ds with
    | .inl q => some (clear q)
    | .inr f =>
      match smallFind ds k with
      | some a => some a
      | none => sides.findSome? (searchSide ds k (f.radius k))

theorem findNarrow_sound (ds : List Q3) (k : ℕ) (a : Fin 3→ℤ) (H : findNarrow ds k=some a) :
    (∃ i,a i≠0) ∧ Narrow ds (k:ℚ) (castQ a) := by
  unfold findNarrow at H
  split at H
  · contradiction
  · rename_i K
    have F := findFrame_exact ds
    cases E : findFrame ds with
    | inl q =>
      simp only [E] at F H
      cases H
      refine ⟨clear_nz q F.1,?_⟩
      intro d D
      rw [dot_comm d,clear_dot,dot_comm q,F.2 _ D,mul_zero,abs_zero]
      exact_mod_cast Nat.pos_of_ne_zero K
    | inr f =>
      rw [E] at H
      cases U : smallFind ds k with
      | some u =>
        simp [U] at H
        subst a
        exact smallFind_sound ds k u U
      | none =>
        simp only [U] at H
        obtain ⟨b,B,S⟩ := List.exists_of_findSome?_eq_some H
        obtain ⟨N,X⟩ := searchSide_sound ds k _ b a S
        exact ⟨(sides_exact a).mp ⟨b,B,X⟩,N⟩

theorem findNarrow_complete (ds : List Q3) (k : ℕ) (K : 0<k)
    (a : Fin 3→ℤ) (A : ∃ i,a i≠0) (N : Narrow ds (k:ℚ) (castQ a)) :
    ∃ a',findNarrow ds k=some a' := by
  unfold findNarrow
  rw [if_neg K.ne']
  have F := findFrame_exact ds
  cases E : findFrame ds with
  | inl q => exact ⟨clear q,rfl⟩
  | inr f =>
    simp only [E] at F
    obtain ⟨F1,F2,F3,D⟩ := F
    have W := radius_bound ds f k (castQ a) F1 F2 F3 D N
    change |(a 0:ℚ)|≤_ ∧ |(a 1:ℚ)|≤_ ∧ |(a 2:ℚ)|≤_ at W
    have Bound (i : Fin 3) : |a i|≤(f.radius k:ℤ) := by
      fin_cases i
      · change |a 0|≤_; exact_mod_cast W.1
      · change |a 1|≤_; exact_mod_cast W.2.1
      · change |a 2|≤_; exact_mod_cast W.2.2
    obtain ⟨b,B,C⟩ := (sides_exact a).mpr A
    obtain ⟨x,X⟩ := searchSide_total ds k _ b a N C Bound
    change ∃ z,(match smallFind ds k with
      | some a => some a
      | none => sides.findSome? (searchSide ds k (f.radius k)))=some z
    cases J : smallFind ds k with
    | some z => exact ⟨z,rfl⟩
    | none =>
      change ∃ z,sides.findSome? (searchSide ds k (f.radius k))=some z
      cases H : sides.findSome? (searchSide ds k (f.radius k)) with
      | some z => exact ⟨z,rfl⟩
      | none =>
        have E := List.findSome?_eq_none_iff.mp H b B
        rw [X] at E
        contradiction

theorem findNarrow_exact (ds : List Q3) (k : ℕ) (K : 0<k) :
    (∃ a,findNarrow ds k=some a) ↔ ∃ a : Fin 3→ℤ,(∃ i,a i≠0) ∧ Narrow ds (k:ℚ) (castQ a) := by
  constructor
  · rintro ⟨a,A⟩
    exact ⟨a,findNarrow_sound ds k a A⟩
  · rintro ⟨a,A,N⟩
    exact findNarrow_complete ds k K a A N

#print axioms findNarrow_exact
end BurningVerified.Symbolic.Refute.Spatial
