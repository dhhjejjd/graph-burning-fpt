import Round6Theorem

namespace BurningVerified.CapacityList
open BurningPartition

/-- Policy exponents depend only on a group bound and a bound on holes. -/
structure Policy (p : ℕ) where
  exponent : ℕ → ℕ
  valid : ∀ Q, admissible p Q (exponent Q)

def Policy.cut {p} (P : Policy p) (Q : ℕ) : ℕ := (2^(P.exponent Q))^2

def Policy.cap {p} (P : Policy p) (Q : ℕ) : ℕ := Nat.sqrt (P.cut Q-1)

def Policy.next {p} (P : Policy p) (Q : ℕ) : ℕ := Q+P.cap Q

def explicitBound (p q : ℕ) : ℕ := 128*(p+q+2)

theorem explicitBound_valid (p q : ℕ) : admissible p q (explicitBound p q) := by
  let a := p+q+2
  let n := 128*a
  have n4 : 4 ≤ n := by dsimp [n,a]; omega
  have P := pow_ge_square n n4
  have pa : p ≤ a := by dsimp [a]; omega
  have qa : q ≤ a := by dsimp [a]; omega
  have a1 : 1 ≤ a := by dsimp [a]; omega
  have np := Nat.mul_le_mul_right (n+1) pa
  have nn : n^2 = 128*(a*n) := by dsimp [n]; ring
  have an := Nat.mul_le_mul_left a n4
  have Q : 4*(2*(q+p*(24*(n+1)+1))+2)+4 ≤ 2*2^n := by nlinarith
  change admissible p q n
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · dsimp [a,n] at *
    nlinarith
  · omega

/-- Executable finite search for the arithmetic cut, not a search for a
    graph or an assignment. The explicit last candidate is proved valid. -/
def findExponent (p q : ℕ) : ℕ :=
  (((List.range (explicitBound p q+1)).find? (fun n => decide (admissible p q n))).getD
    (explicitBound p q))

theorem findExponent_valid (p q : ℕ) : admissible p q (findExponent p q) := by
  unfold findExponent
  generalize h : (List.range (explicitBound p q+1)).find? (fun n => decide (admissible p q n)) = x
  cases x with
  | none => exact explicitBound_valid p q
  | some n =>
    have b := List.find?_some h
    change admissible p q n
    simpa only [decide_eq_true_eq] using b

def verifiedPolicy (p : ℕ) : Policy p := ⟨findExponent p,findExponent_valid p⟩

/-- The number of slots at each small demand is deterministic. The
    schedule stops at the first demand meeting the current threshold. -/
def Policy.schedule {p} (P : Policy p) : ℕ → List ℕ → List ℕ
  | _,[] => []
  | Q,d::ds =>
    if d < P.cut Q then P.cap Q :: P.schedule (P.next Q) ds else []

/-- A bound on total slots independent of m and actual demand sizes. -/
def Policy.slotBound {p} (P : Policy p) : ℕ → ℕ → ℕ
  | _,0 => 0
  | Q,n+1 => P.cap Q + P.slotBound (P.next Q) n

theorem Policy.schedule_len {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) :
    (P.schedule Q ds).length ≤ ds.length := by
  induction ds generalizing Q with
  | nil => simp [Policy.schedule]
  | cons d ds ih =>
    by_cases h : d < P.cut Q
    · simp [Policy.schedule,h,ih]
    · simp [Policy.schedule,h]

theorem Policy.schedule_bound {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) :
    (P.schedule Q ds).sum ≤ P.slotBound Q ds.length := by
  induction ds generalizing Q with
  | nil => simp [Policy.schedule,Policy.slotBound]
  | cons d ds ih =>
    by_cases h : d < P.cut Q
    · simp [Policy.schedule,Policy.slotBound,h,ih]
    · simp [Policy.schedule,h]

#print axioms findExponent_valid
#print axioms Policy.schedule_bound
end BurningVerified.CapacityList
