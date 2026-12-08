import ColumnModel
import Mathlib.Tactic.Ring

namespace BurningVerified.Symbolic.Refute

abbrev Row := SparseRow ℕ
abbrev Use := ℕ × ℕ

def scale (k : ℤ) (ts : List (Term ℕ)) : List (Term ℕ) :=
  ts.map (fun (j,a) => (j,k*a))

theorem dot_scale (v : ℕ → ℤ) (k : ℤ) (ts : List (Term ℕ)) :
    dot v (scale k ts)=k*dot v ts := by
  induction ts with
  | nil => simp [dot,scale]
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    change (k*a)*v j + dot v (scale k ts) = k*(a*v j+dot v ts)
    rw [ih]; ring

def addCoeff (t : Term ℕ) : List (Term ℕ) → List (Term ℕ)
  | [] => [t]
  | s::ss => if t.1=s.1 then (s.1,t.2+s.2)::ss else s::addCoeff t ss

theorem dot_addCoeff (v : ℕ → ℤ) (t : Term ℕ) (ts : List (Term ℕ)) :
    dot v (addCoeff t ts) = t.2*v t.1 + dot v ts := by
  induction ts with
  | nil => simp [addCoeff,dot]
  | cons s ss ih =>
    by_cases H : t.1=s.1
    · simp only [addCoeff,if_pos H,List.map_cons,List.sum_cons,dot]
      rw [H]; ring
    · simp only [addCoeff,if_neg H]
      change s.2*v s.1+dot v (addCoeff t ss)=t.2*v t.1+(s.2*v s.1+dot v ss)
      rw [ih]; ring

def normalize : List (Term ℕ) → List (Term ℕ)
  | [] => []
  | t::ts => addCoeff t (normalize ts)

theorem dot_normalize (v : ℕ → ℤ) (ts : List (Term ℕ)) :
    dot v (normalize ts) = dot v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [normalize,dot_addCoeff,ih]; rfl

theorem dot_zero_coeff (v : ℕ → ℤ) (ts : List (Term ℕ))
    (H : ∀ t∈ts, t.2=0) : dot v ts=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.2*v t.1 + dot v ts=0
    rw [H _ (by simp),ih (fun a A => H a (List.mem_cons_of_mem t A))]
    simp

def plusScaled (k : ℕ) (a b : Row) : Row :=
  ⟨scale k a.terms ++ b.terms,(k : ℤ)*a.rhs+b.rhs⟩

def combine (rs : List Row) : List Use → Option Row
  | [] => some ⟨[],0⟩
  | (j,k)::xs =>
    match rs[j]?, combine rs xs with
    | some row,some tail => some (plusScaled k row tail)
    | _,_ => none

theorem combine_sound (rs : List Row) (xs : List Use) (q : Row)
    (A : combine rs xs=some q) (v : ℕ → ℤ) (H : ∀ r∈rs,r.holds v) : q.holds v := by
  induction xs generalizing q with
  | nil => cases A; exact le_rfl
  | cons p xs ih =>
    obtain ⟨j,k⟩ := p
    unfold combine at A
    split at A
    · rename_i a b R B
      injection A with E
      subst q
      have L := H a (List.mem_of_getElem? R)
      have T := ih b B
      change dot v a.terms ≤ a.rhs at L
      change dot v b.terms ≤ b.rhs at T
      change dot v (scale k a.terms++b.terms) ≤ (k : ℤ)*a.rhs+b.rhs
      rw [dot_append,dot_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left L (Int.natCast_nonneg k)) T
    · contradiction

def closes (r : Row) : Bool :=
  decide (r.rhs < 0) && (normalize r.terms).all (fun t => decide (t.2=0))

theorem closes_sound (r : Row) (A : closes r=true) (v : ℕ → ℤ) (H : r.holds v) : False := by
  unfold closes at A
  simp only [Bool.and_eq_true] at A
  obtain ⟨B,C⟩ := A
  have E := dot_zero_coeff v (normalize r.terms) (fun t T =>
    of_decide_eq_true (List.all_eq_true.mp C t T))
  rw [dot_normalize] at E
  change dot v r.terms ≤ r.rhs at H
  have F : r.rhs < 0 := of_decide_eq_true B
  omega

def divTerms (k : ℤ) (ts : List (Term ℕ)) : List (Term ℕ) :=
  ts.map (fun (i,a) => (i,a/k))

theorem dot_divTerms (k : ℤ) (ts : List (Term ℕ)) (v : ℕ → ℤ)
    (H : ∀ t∈ts, t.2%k=0) : dot v (divTerms k ts)*k = dot v ts := by
  induction ts with
  | nil => simp [divTerms,dot]
  | cons t ts ih =>
    have E : t.2/k*k=t.2 := Int.ediv_mul_cancel_of_emod_eq_zero (H t (by simp))
    change ((t.2/k)*v t.1 + dot v (divTerms k ts))*k = t.2*v t.1+dot v ts
    rw [add_mul,mul_right_comm (t.2/k) (v t.1) k,E,
      ih (fun a A => H a (List.mem_cons_of_mem t A))]

/-- All LHS coefficients must divide exactly AFTER collecting like terms.
    Only the right side is rounded down. -/
def roundRow (k : ℕ) (r : Row) : Option Row :=
  let ts := normalize r.terms
  if k>0 && ts.all (fun t => decide (t.2%(k : ℤ)=0)) then
    some ⟨divTerms k ts,r.rhs/k⟩
  else none

theorem roundRow_sound (k : ℕ) (r q : Row) (A : roundRow k r=some q)
    (v : ℕ → ℤ) (H : r.holds v) : q.holds v := by
  unfold roundRow at A
  dsimp only at A
  split at A
  · rename_i R
    simp only [Bool.and_eq_true] at R
    obtain ⟨K,T⟩ := R
    injection A with E
    subst q
    have P : 0<(k : ℤ) := Int.natCast_pos.mpr (of_decide_eq_true K)
    change dot v (divTerms k (normalize r.terms)) ≤ r.rhs/k
    rw [Int.le_ediv_iff_mul_le P,dot_divTerms _ _ _ (fun t Tt =>
      of_decide_eq_true (List.all_eq_true.mp T t Tt)),dot_normalize]
    exact H
  · contradiction

def low (ts : List (Term ℕ)) (b : ℤ) : Row := ⟨ts,b⟩
def high (ts : List (Term ℕ)) (b : ℤ) : Row := ⟨scale (-1) ts,-(b+1)⟩

theorem split_total (ts : List (Term ℕ)) (b : ℤ) (v : ℕ → ℤ) :
    (low ts b).holds v ∨ (high ts b).holds v := by
  change dot v ts≤b ∨ dot v (scale (-1) ts)≤-(b+1)
  rw [dot_scale]
  omega

theorem low_exact (ts : List (Term ℕ)) (b : ℤ) (v : ℕ → ℤ) :
    (low ts b).holds v ↔ dot v ts≤b := Iff.rfl

theorem high_exact (ts : List (Term ℕ)) (b : ℤ) (v : ℕ → ℤ) :
    (high ts b).holds v ↔ b<dot v ts := by
  change dot v (scale (-1) ts)≤-(b+1) ↔ _
  rw [dot_scale]
  omega

def upperRow (j : ℕ) (v : ℤ) : Row := ⟨[(j,1)],v⟩
def lowerRow (j : ℕ) (v : ℤ) : Row := ⟨[(j,-1)],-v⟩

deriving instance DecidableEq for SparseRow

structure Pin where
  value : ℤ
  lower : ℕ
  upper : ℕ

def pinsValue (pins : List Pin) (j : ℕ) : ℤ :=
  (pins[j]?.map Pin.value).getD 0

def pinOK (rs : List Row) (pins : List Pin) (j : ℕ) : Bool :=
  match pins[j]? with
  | none => false
  | some p => decide (rs[p.lower]?=some (lowerRow j p.value) ∧ rs[p.upper]?=some (upperRow j p.value))

theorem pinOK_exact (rs : List Row) (pins : List Pin) (j : ℕ) :
    pinOK rs pins j=true ↔
      ∃ p, pins[j]?=some p ∧ rs[p.lower]?=some (lowerRow j p.value) ∧
        rs[p.upper]?=some (upperRow j p.value) := by
  cases P : pins[j]? <;> simp [pinOK,P]

theorem pin_value (rs : List Row) (pins : List Pin) (j : ℕ) (P : pinOK rs pins j=true)
    (v : ℕ → ℤ) (H : ∀ r∈rs,r.holds v) : v j=pinsValue pins j := by
  obtain ⟨p,R,L,U⟩ := (pinOK_exact rs pins j).mp P
  have Z := H _ (List.mem_of_getElem? L)
  have W := H _ (List.mem_of_getElem? U)
  simp [SparseRow.holds,lowerRow,upperRow,dot] at Z W
  simp only [pinsValue,R,Option.map_some,Option.getD_some]
  omega

/-- Close a fixed point using one violated row and two precise singleton
    bounds per column. This rule is also useful when reconstructing a
    complete finite-box refutation. -/
def checkPoint (w : ℕ) (rs : List Row) (bad : ℕ) (pins : List Pin) : Bool :=
  match rs[bad]? with
  | none => false
  | some r =>
    decide (pins.length=w) && (List.range w).all (pinOK rs pins) &&
      r.terms.all (fun t => decide (t.1<w)) &&
      decide (r.rhs<dot (pinsValue pins) r.terms)

theorem checkPoint_sound (w : ℕ) (rs : List Row) (bad : ℕ) (pins : List Pin)
    (A : checkPoint w rs bad pins=true) (v : ℕ → ℤ) (H : ∀ r∈rs,r.holds v) : False := by
  unfold checkPoint at A
  split at A
  · contradiction
  · rename_i r R
    simp only [Bool.and_eq_true] at A
    have EQ : dot v r.terms=dot (pinsValue pins) r.terms := by
      apply dot_congr_terms
      intro t T
      have D : t.1<w := of_decide_eq_true (List.all_eq_true.mp A.1.2 t T)
      exact pin_value rs pins _ (List.all_eq_true.mp A.1.1.2 _ (List.mem_range.mpr D)) v H
    have L : dot v r.terms≤r.rhs := H r (List.mem_of_getElem? R)
    have F : r.rhs<dot (pinsValue pins) r.terms := of_decide_eq_true A.2
    omega

inductive Proof where
  | close (rows : List Use)
  | point (bad : ℕ) (pins : List Pin)
  | cut (rows : List Use) (divisor : ℕ) (after : Proof)
  | split (ts : List (Term ℕ)) (b : ℤ) (below above : Proof)

def checkTree (width : ℕ) (rs : List Row) : Proof → Bool
  | .close uses =>
    match combine rs uses with
    | none => false
    | some row => closes row
  | .point bad pins => checkPoint width rs bad pins
  | .cut uses k after =>
    match (combine rs uses).bind (roundRow k) with
    | none => false
    | some row => checkTree width (row::rs) after
  | .split ts b below above =>
    ts.all (fun t => decide (t.1<width)) &&
      checkTree width (low ts b::rs) below && checkTree width (high ts b::rs) above

theorem checkTree_sound (width : ℕ) (rs : List Row) (p : Proof)
    (A : checkTree width rs p=true) (v : ℕ → ℤ) (H : ∀ r∈rs,r.holds v) : False := by
  induction p generalizing rs with
  | close uses =>
    unfold checkTree at A
    split at A
    · contradiction
    · rename_i row E
      exact closes_sound row A v (combine_sound rs uses row E v H)
  | point bad pins => exact checkPoint_sound width rs bad pins A v H
  | cut uses k after ih =>
    cases E : combine rs uses with
    | none => simp [checkTree,E] at A
    | some r =>
      cases R : roundRow k r with
      | none => simp [checkTree,E,R] at A
      | some q =>
        have T := roundRow_sound k r q R v (combine_sound rs uses r E v H)
        apply ih (q::rs) (by simpa [checkTree,E,R] using A)
        intro x X
        rcases List.mem_cons.mp X with rfl|X
        · exact T
        · exact H x X
  | split ts b below above ihb iha =>
    have A' : checkTree width (low ts b::rs) below=true ∧
        checkTree width (high ts b::rs) above=true := by
      simp only [checkTree,Bool.and_eq_true] at A
      exact ⟨A.1.2,A.2⟩
    rcases split_total ts b v with B|B
    · apply ihb (low ts b::rs) A'.1
      intro x X
      rcases List.mem_cons.mp X with rfl|X
      · exact B
      · exact H x X
    · apply iha (high ts b::rs) A'.2
      intro x X
      rcases List.mem_cons.mp X with rfl|X
      · exact B
      · exact H x X

def checkNumbered (A : Numbered) (p : Proof) : Bool :=
  A.rows.all (fun r => r.terms.all (fun t => decide (t.1<A.width))) &&
    checkTree A.width A.rows p

theorem checkNumbered_sound (A : Numbered) (p : Proof) (H : checkNumbered A p=true) :
    ¬∃ xs, Symbolic.check A xs=true := by
  rintro ⟨xs,X⟩
  simp only [checkNumbered,Bool.and_eq_true] at H
  exact checkTree_sound _ _ _ H.2 _ ((Symbolic.check_iff A xs).mp X).2

#print axioms combine_sound
#print axioms roundRow_sound
#print axioms checkPoint_sound
#print axioms checkTree_sound
#print axioms checkNumbered_sound
end BurningVerified.Symbolic.Refute
