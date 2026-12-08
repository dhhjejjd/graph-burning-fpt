import RefuteComplete

namespace BurningVerified.Symbolic.Refute

inductive Answer where
  | model (xs : List ℤ)
  | refutation (p : Proof)

def Answer.valid (w : ℕ) (rs : List Row) : Answer → Prop
  | .model xs => Symbolic.check ⟨w,rs⟩ xs=true
  | .refutation p => checkTree w rs p=true

def pinned (rs : List Row) (j : ℕ) (v : ℤ) : Prop :=
  lowerRow j v∈rs ∧ upperRow j v∈rs

def pinList (w : ℕ) (xs : List ℤ) (rs : List Row) : List Pin :=
  List.ofFn fun j : Fin w =>
    let v := modelVal xs j
    ⟨v,rs.idxOf (lowerRow j v),rs.idxOf (upperRow j v)⟩

theorem pinList_get (w : ℕ) (xs : List ℤ) (rs : List Row) (j : ℕ) (J : j<w) :
    (pinList w xs rs)[j]? =
      some ⟨modelVal xs j,rs.idxOf (lowerRow j (modelVal xs j)),rs.idxOf (upperRow j (modelVal xs j))⟩ := by
  simp [pinList,J]

theorem pinList_value (w : ℕ) (xs : List ℤ) (rs : List Row) (j : ℕ) (J : j<w) :
    pinsValue (pinList w xs rs) j=modelVal xs j := by
  simp [pinsValue,pinList_get w xs rs j J]

theorem pinList_ok (w : ℕ) (xs : List ℤ) (rs : List Row) (j : ℕ) (J : j<w)
    (P : pinned rs j (modelVal xs j)) : pinOK rs (pinList w xs rs) j=true := by
  apply (pinOK_exact rs _ j).mpr
  exact ⟨_,pinList_get w xs rs j J,List.getElem?_idxOf P.1,List.getElem?_idxOf P.2⟩

def violated (xs : List ℤ) (r : Row) : Bool := decide (r.rhs<dot (modelVal xs) r.terms)

def solvePoint (w : ℕ) (xs : List ℤ) (rs : List Row) : Answer :=
  match rs.findIdx? (violated xs) with
  | none => .model xs
  | some bad => .refutation (.point bad (pinList w xs rs))

theorem solvePoint_valid (w : ℕ) (xs : List ℤ) (rs : List Row) (L : xs.length=w)
    (W : wellScoped w rs) (P : ∀ j < w,pinned rs j (modelVal xs j)) :
    (solvePoint w xs rs).valid w rs := by
  unfold solvePoint
  split
  · rename_i E
    apply (Symbolic.check_iff _ _).mpr
    refine ⟨L,fun r R => ?_⟩
    have F := List.findIdx?_eq_none_iff.mp E r R
    simp only [violated,decide_eq_false_iff_not] at F
    exact le_of_not_gt F
  · rename_i j E
    obtain ⟨J,H,_⟩ := List.findIdx?_eq_some_iff_getElem.mp E
    let r := rs[j]
    have M : rs[j]?=some r := List.getElem?_eq_getElem J
    have RM := List.mem_of_getElem? M
    change checkPoint w rs j _=true
    have Eq : dot (pinsValue (pinList w xs rs)) r.terms = dot (modelVal xs) r.terms :=
      dot_congr_terms r.terms _ _ (fun t T => pinList_value w xs rs _ (W r RM t T))
    have Len : (pinList w xs rs).length=w := List.length_ofFn
    simp only [checkPoint,M,Bool.and_eq_true,decide_eq_true_eq,Eq,Len,true_and]
    refine ⟨⟨List.all_eq_true.mpr (fun k K =>
      pinList_ok w xs rs k (List.mem_range.mp K) (P k (List.mem_range.mp K))),
      List.all_eq_true.mpr (fun t T => decide_eq_true (W r RM t T))⟩,of_decide_eq_true H⟩

def exploreInterval (next : ℤ → List Row → Answer) (j : ℕ) :
    ℕ → ℤ → List Row → Answer
  | 0,v,rs => next v rs
  | d+1,v,rs =>
    match next v (upperRow j v::rs) with
    | .model xs => .model xs
    | .refutation p =>
      match exploreInterval next j d (v+1) (lowerRow j (v+1)::rs) with
      | .model xs => .model xs
      | .refutation q => .refutation (.split [(j,1)] v p q)

def boundsPresent (B : ℕ → (ℤ × ℤ)) (i w : ℕ) (rs : List Row) : Prop :=
  ∀ j, i≤j → j<w →
    (B j).1≤(B j).2 ∧ lowerRow j (B j).1∈rs ∧ upperRow j (B j).2∈rs

def prefixPresent (i : ℕ) (xs : List ℤ) (rs : List Row) : Prop :=
  ∀ j < i,pinned rs j (modelVal xs j)

def search (w : ℕ) (B : ℕ → ℤ × ℤ) : ℕ → ℕ → List ℤ → List Row → Answer
  | 0,_,xs,rs => solvePoint w xs rs
  | n+1,i,xs,rs =>
    exploreInterval (fun v rows => search w B n (i+1) (xs++[v]) rows) i
      ((B i).2-(B i).1).toNat (B i).1 rs

theorem model_cons_weaken (w : ℕ) (rs : List Row) (r : Row) (xs : List ℤ)
    (H : (Answer.model xs).valid w (r::rs)) : (Answer.model xs).valid w rs := by
  obtain ⟨L,R⟩ := (check_iff _ _).mp H
  exact (check_iff _ _).mpr ⟨L,fun s S => R s (List.mem_cons_of_mem r S)⟩

theorem prefix_cons (i : ℕ) (xs : List ℤ) (rs : List Row) (r : Row)
    (H : prefixPresent i xs rs) : prefixPresent i xs (r::rs) :=
  fun j J => ⟨List.mem_cons_of_mem r (H j J).1,List.mem_cons_of_mem r (H j J).2⟩

theorem bounds_cons (B : ℕ → ℤ × ℤ) (i w : ℕ) (rs : List Row) (r : Row)
    (H : boundsPresent B i w rs) : boundsPresent B i w (r::rs) := by
  intro j J W
  obtain ⟨R,L,U⟩ := H j J W
  exact ⟨R,List.mem_cons_of_mem r L,List.mem_cons_of_mem r U⟩

theorem prefix_append (i : ℕ) (xs : List ℤ) (rs : List Row) (v : ℤ)
    (L : xs.length=i) (F : prefixPresent i xs rs) (P : pinned rs i v) :
    prefixPresent (i+1) (xs++[v]) rs := by
  intro j J
  by_cases K : j < i
  · have E : modelVal (xs++[v]) j=modelVal xs j := by
      unfold modelVal
      rw [List.getElem?_append_left (by omega)]
    rw [E]
    exact F j K
  · have Eq : j=i := by omega
    subst j
    have E : modelVal (xs++[v]) i=v := by
      unfold modelVal
      rw [List.getElem?_append_right (by omega : xs.length ≤ i)]
      simp [L]
    rw [E]
    exact P

set_option maxHeartbeats 1200000 in
theorem search_valid (w : ℕ) (B : ℕ → ℤ × ℤ) (n i : ℕ) (E : i+n=w)
    (xs : List ℤ) (rs : List Row) (L : xs.length=i) (W : wellScoped w rs)
    (F : prefixPresent i xs rs) (D : boundsPresent B i w rs) :
    (search w B n i xs rs).valid w rs := by
  induction n generalizing i xs rs with
  | zero => exact solvePoint_valid w xs rs (by omega) W (fun j J => F j (by omega))
  | succ n ih =>
    have IW : i<w := by omega
    let next := fun v rows => search w B n (i+1) (xs++[v]) rows
    have NV (z : ℤ) (rows : List Row) (W : wellScoped w rows) (F : prefixPresent i xs rows)
        (D : boundsPresent B (i+1) w rows) (P : pinned rows i z) :
        (next z rows).valid w rows :=
      ih (i+1) (by omega) (xs++[z]) rows (by simp [L]) W (prefix_append i xs rows z L F P) D
    have Walk (d : ℕ) (lo : ℤ) (S : List Row) (W : wellScoped w S)
        (F : prefixPresent i xs S) (D : boundsPresent B (i+1) w S)
        (A : lowerRow i lo∈S) (C : upperRow i (lo+(d:ℤ))∈S) :
        (exploreInterval next i d lo S).valid w S := by
      induction d generalizing lo S with
      | zero => exact NV lo S W F D ⟨A,by simpa using C⟩
      | succ d sub =>
        let l := upperRow i lo
        let r := lowerRow i (lo+1)
        have WL : wellScoped w (l::S) := scoped_cons W _ (by simp [l,upperRow,IW])
        have WR : wellScoped w (r::S) := scoped_cons W _ (by simp [r,lowerRow,IW])
        have VP := NV lo (l::S) WL (prefix_cons _ _ _ _ F) (bounds_cons _ _ _ _ _ D)
          ⟨List.mem_cons_of_mem _ A,by simp [l]⟩
        have U : upperRow i (lo+1+(d:ℤ))∈r::S := by
          have Q : lo+1+(d:ℤ)=lo+((d+1:ℕ):ℤ) := by omega
          rw [Q]
          exact List.mem_cons_of_mem _ C
        unfold exploreInterval
        change (match next lo (l::S) with
          | .model ans => Answer.model ans
          | .refutation p =>
            match exploreInterval next i d (lo+1) (r::S) with
            | .model ans => Answer.model ans
            | .refutation q => Answer.refutation (.split [(i,1)] lo p q)).valid w S
        cases M : next lo (l::S) with
        | model ans =>
          rw [M] at VP
          exact model_cons_weaken _ _ _ _ VP
        | refutation p =>
          rw [M] at VP
          have VQ := sub (lo+1) (r::S) WR (prefix_cons _ _ _ _ F) (bounds_cons _ _ _ _ _ D)
            (by simp [r]) U
          cases N : exploreInterval next i d (lo+1) (r::S) with
          | model ans =>
            rw [N] at VQ
            exact model_cons_weaken _ _ _ _ VQ
          | refutation q =>
            rw [N] at VQ
            change checkTree w S (.split [(i,1)] lo p q)=true
            have Y : high [(i,1)] lo=r := by simp [high,scale,r,lowerRow]
            have Z : low [(i,1)] lo=l := rfl
            have P : checkTree w (l::S) p=true := VP
            have Q : checkTree w (r::S) q=true := VQ
            simp [checkTree,IW,Y,Z,P,Q]
    obtain ⟨D0,DL,DU⟩ := D i (le_refl _) IW
    have E' : (B i).1+((((B i).2-(B i).1).toNat:ℕ):ℤ)=(B i).2 := by omega
    exact Walk _ _ _ W F (fun j J W => D j (by omega) W) DL (by rwa [E'])

def solveBox (A : Numbered) (B : ℕ → ℕ) : Answer :=
  search A.width (fun j => (-(B j:ℤ),B j)) A.width 0 [] (addBox A B).rows

theorem solveBox_valid (A : Numbered) (B : ℕ → ℕ) (H : wellScoped A.width A.rows) :
    (solveBox A B).valid A.width (addBox A B).rows := by
  unfold solveBox
  apply search_valid A.width (fun j => (-(B j:ℤ),B j)) A.width 0 (by simp) []
    (addBox A B).rows rfl (scoped_addBox A B H) (by simp [prefixPresent])
  intro j _ J
  have X (r : Row) (R : r∈[lowerRow j (-(B j:ℤ)),upperRow j (B j)]) :
      r∈(addBox A B).rows :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr J,R⟩)
  change -(B j : ℤ) ≤ (B j : ℤ) ∧ _ ∧ _
  exact ⟨by omega,X _ (by simp),X _ (by simp)⟩

#print axioms search_valid
#print axioms solveBox_valid
end BurningVerified.Symbolic.Refute
