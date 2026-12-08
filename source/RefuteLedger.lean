import RefuteTighten
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BurningVerified.Symbolic.Refute

structure Ref where
  val : ℤ
  idx : ℕ

structure Cell where
  lo : Ref
  hi : Ref

abbrev Ledger := ℕ → Cell

def verified (w : ℕ) (rs : List Row) (L : Ledger) : Prop :=
  ∀ j, j < w → readUnit rs j (-1) (L j).lo.idx = some (-(L j).lo.val) ∧
                readUnit rs j 1 (L j).hi.idx = some (L j).hi.val

def consistent (w : ℕ) (L : Ledger) : Prop :=
  ∀ j, j < w → (L j).lo.val ≤ (L j).hi.val

def cardinal (c : Cell) : ℕ := (c.hi.val-c.lo.val+1).toNat

def mass (w : ℕ) (L : Ledger) : ℕ :=
  ∑ j ∈ Finset.range w, cardinal (L j)

def shiftRef (r : Ref) : Ref := ⟨r.val,r.idx+1⟩
def shiftCell (c : Cell) : Cell := ⟨shiftRef c.lo,shiftRef c.hi⟩

inductive Side where
  | lower
  | upper
  deriving DecidableEq

def evolve (L : Ledger) (j : ℕ) (side : Side) (value : ℤ) : Ledger :=
  fun u =>
    if u=j then
      match side with
      | .lower => ⟨⟨value,0⟩,shiftRef (L u).hi⟩
      | .upper => ⟨shiftRef (L u).lo,⟨value,0⟩⟩
    else shiftCell (L u)

structure Move where
  hint : Hint
  j : ℕ
  side : Side
  value : ℤ

def Move.strict (M : Move) (L : Ledger) : Prop :=
  match M.side with
  | .lower => (L M.j).lo.val<M.value
  | .upper => M.value<(L M.j).hi.val

def Move.unit (M : Move) : Prop :=
  match M.side with
  | .lower => readUnit [M.hint.newRow] M.j (-1) 0 = some (-M.value)
  | .upper => readUnit [M.hint.newRow] M.j 1 0 = some M.value

def Move.replays (M : Move) (rs : List Row) : Prop :=
  (combine rs M.hint.uses).bind (roundRow M.hint.divisor)=some M.hint.newRow

theorem readUnit_succ (rs : List Row) (r : Row) (j : ℕ) (a : ℤ) (i : ℕ) :
    readUnit (r::rs) j a (i+1) = readUnit rs j a i := by simp [readUnit]

theorem readUnit_head (rs : List Row) (r : Row) (j : ℕ) (a : ℤ) :
    readUnit (r::rs) j a 0 = readUnit [r] j a 0 := by simp [readUnit]

theorem evolve_verified (w : ℕ) (rs : List Row) (L : Ledger) (M : Move)
    (B : verified w rs L) (U : M.unit) :
    verified w (M.hint.newRow::rs) (evolve L M.j M.side M.value) := by
  intro i I
  obtain ⟨Bl,Bu⟩ := B i I
  by_cases E : i=M.j
  · subst i
    cases S : M.side
    · simpa [evolve,S,readUnit_head,shiftRef,readUnit_succ] using
        And.intro (show readUnit [M.hint.newRow] M.j (-1) 0=some (-M.value) by simpa [Move.unit,S] using U) Bu
    · simpa [evolve,S,readUnit_head,shiftRef,readUnit_succ] using
        And.intro Bl (show readUnit [M.hint.newRow] M.j 1 0=some M.value by simpa [Move.unit,S] using U)
  · simpa [evolve,E,shiftCell,shiftRef,readUnit_succ] using And.intro Bl Bu

theorem cardinal_target (L : Ledger) (M : Move) (S : M.strict L)
    (C : (L M.j).lo.val ≤ (L M.j).hi.val) :
    cardinal (evolve L M.j M.side M.value M.j) < cardinal (L M.j) := by
  unfold Move.strict at S
  cases D : M.side <;> simp [evolve,cardinal,shiftRef,D] at S ⊢ <;> omega

theorem evolve_mass_lt (w : ℕ) (L : Ledger) (M : Move) (J : M.j<w)
    (S : M.strict L) (C : consistent w L) :
    mass w (evolve L M.j M.side M.value) < mass w L := by
  classical
  unfold mass
  apply Finset.sum_lt_sum
  · intro i I
    by_cases E : i=M.j
    · subst i
      exact (cardinal_target L M S (C _ J)).le
    · simp [evolve,E,cardinal,shiftCell,shiftRef]
  · exact ⟨M.j,Finset.mem_range.mpr J,cardinal_target L M S (C _ J)⟩

def toGuide (w : ℕ) (L : Ledger) : Guide :=
  fun j => if j<w then some ((L j).lo.idx,(L j).hi.idx) else none

def onCandidate (w : ℕ) (rs : List Row) (L : Ledger) (row j : ℕ) : Option Move := do
  if j<w then
    let h ← propose rs (toGuide w L) row j
    match readUnit [h.newRow] j 1 0 with
    | some up => if up<(L j).hi.val then some ⟨h,j,.upper,up⟩ else none
    | none =>
      match readUnit [h.newRow] j (-1) 0 with
      | some rhs => if (L j).lo.val < -rhs then some ⟨h,j,.lower,-rhs⟩ else none
      | none => none
  else none

theorem onCandidate_good (w : ℕ) (rs : List Row) (L : Ledger) (row j : ℕ) (M : Move)
    (T : onCandidate w rs L row j=some M) :
    M.j=j ∧ j<w ∧ M.strict L ∧ M.unit ∧ M.replays rs := by
  by_cases J : j<w
  · cases E : propose rs (toGuide w L) row j with
    | none => simp [onCandidate,J,E] at T
    | some h =>
      have P := propose_replays rs _ row j h E
      cases U : readUnit [h.newRow] j 1 0 with
      | some up =>
        by_cases K : up<(L j).hi.val
        · have Q : (⟨h,j,.upper,up⟩ : Move)=M := by simpa [onCandidate,J,E,U,K] using T
          subst M
          exact ⟨rfl,J,K,U,P⟩
        · simp [onCandidate,J,E,U,K] at T
      | none =>
        cases D : readUnit [h.newRow] j (-1) 0 with
        | none => simp [onCandidate,J,E,U,D] at T
        | some rhs =>
          by_cases K : (L j).lo.val < -rhs
          · have Q : (⟨h,j,.lower,-rhs⟩ : Move)=M := by simpa [onCandidate,J,E,U,D,K] using T
            subst M
            exact ⟨rfl,J,K,by simpa [Move.unit] using D,P⟩
          · simp [onCandidate,J,E,U,D,K] at T
  · simp [onCandidate,J] at T

def chooseMove (w : ℕ) (rs : List Row) (L : Ledger) : Option Move :=
  (List.range rs.length).findSome? fun row =>
    match rs[row]? with
    | none => none
    | some r => (compactTerms r.terms).findSome? (fun t => onCandidate w rs L row t.1)

theorem chooseMove_good (w : ℕ) (rs : List Row) (L : Ledger) (M : Move)
    (A : chooseMove w rs L=some M) : M.j<w ∧ M.strict L ∧ M.unit ∧ M.replays rs := by
  obtain ⟨row,_,R⟩ := List.exists_of_findSome?_eq_some A
  split at R
  · contradiction
  · obtain ⟨t,_,T⟩ := List.exists_of_findSome?_eq_some R
    have O := onCandidate_good _ _ _ _ _ _ T
    rw [← O.1] at O
    exact O.2

def findConflict (w : ℕ) (L : Ledger) : Option ℕ :=
  (List.range w).find? (fun j => decide ((L j).hi.val < (L j).lo.val))

theorem findConflict_none {w : ℕ} {L : Ledger} (A : findConflict w L=none) :
    consistent w L := by
  intro j J
  have Z := List.find?_eq_none.mp A j (List.mem_range.mpr J)
  simpa using Z

theorem findConflict_some {w : ℕ} {L : Ledger} {j : ℕ} (A : findConflict w L=some j) :
    j<w ∧ (L j).hi.val<(L j).lo.val := by
  have Z : decide ((L j).hi.val < (L j).lo.val)=true := List.find?_some
    (p := fun j => decide ((L j).hi.val < (L j).lo.val)) A
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some A),of_decide_eq_true Z⟩

def boxClose (L : Ledger) (j : ℕ) : Proof := .close [((L j).lo.idx,1),((L j).hi.idx,1)]

theorem boxClose_checked (w : ℕ) (rs : List Row) (L : Ledger) (j : ℕ)
    (V : verified w rs L) (E : findConflict w L=some j) :
    checkTree w rs (boxClose L j)=true := by
  obtain ⟨J,T⟩ := findConflict_some E
  obtain ⟨l,L0,L1,L2⟩ := readUnit_spec _ _ _ _ _ (V j J).1
  obtain ⟨u,U0,U1,U2⟩ := readUnit_spec _ _ _ _ _ (V j J).2
  let z : Row := ⟨[],0⟩
  let q := plusScaled 1 l (plusScaled 1 u z)
  have C : combine rs [((L j).lo.idx,1),((L j).hi.idx,1)]=some q := by
    simp [combine,L0,U0,q,z]
  have B : q.rhs<0 := by
    simp only [q,plusScaled,Int.natCast_one,one_mul,L1,U1,z,add_zero]
    omega
  have H (v) : dot v q.terms=0 := by
    simp only [q,plusScaled,dot_append,dot_scale,Int.natCast_one,one_mul,L2,U2]
    change -1 * v j + (v j + 0)=0
    ring
  simpa [checkTree,boxClose,C] using closes_of q B H

def seededLedger (A : Numbered) (B : ℕ → ℕ) : Ledger :=
  fun j => let rs := (addBox A B).rows
           ⟨⟨-(B j:ℤ),rs.idxOf (lowerRow j (-(B j:ℤ)))⟩,
             ⟨(B j:ℤ),rs.idxOf (upperRow j (B j:ℤ))⟩⟩

theorem seeded_verified (A : Numbered) (B : ℕ → ℕ) :
    verified A.width (addBox A B).rows (seededLedger A B) := by
  intro j J
  let rs := (addBox A B).rows
  have H (r : Row) (R : r∈[lowerRow j (-(B j:ℤ)),upperRow j (B j:ℤ)]) : r∈rs :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr J,R⟩)
  have L := readUnit_complete rs j (-1) _ _ (List.getElem?_idxOf (H _ (by simp))) (show
    compactTerms (lowerRow j (-(B j:ℤ))).terms = [(j,-1)] from rfl)
  have U := readUnit_complete rs j 1 _ _ (List.getElem?_idxOf (H _ (by simp))) (show
    compactTerms (upperRow j (B j:ℤ)).terms = [(j,1)] from rfl)
  exact ⟨L,U⟩

#print axioms evolve_verified
#print axioms evolve_mass_lt
#print axioms chooseMove_good
#print axioms boxClose_checked
end BurningVerified.Symbolic.Refute
