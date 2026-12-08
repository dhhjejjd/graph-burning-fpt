import ReducedFiniteScan
set_option maxHeartbeats 1300000
namespace BurningVerified.Symbolic.Refute.ReducedScan

def stepCached {α : Type} (w : α→ℚ) (p : α × ℚ) (x : α) : α × ℚ :=
  let v := w x
  if p.2≤v then p else (x,v)

theorem cachedCorrect {α : Type} (w : α→ℚ) (xs : List α) (a : α) :
    xs.foldl (stepCached w) (a,w a) = (minIn w xs a,w (minIn w xs a)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    by_cases H : w a≤w x
    · simpa [minIn,stepCached,H] using ih a
    · simpa [minIn,stepCached,H] using ih x

def pick3Cached (w : Triple→ℚ) : Triple :=
  let e : Triple := (1,0,0)
  ((grid3.filter (fun a=>decide (a≠(0,0,0)))).foldl (stepCached w) (e,w e)).1

def pick2Cached (w : Pair→ℚ) : Pair :=
  let e : Pair := (1,0)
  ((grid2.filter (fun a=>decide (a≠(0,0)))).foldl (stepCached w) (e,w e)).1

@[simp] theorem pick3Cached_eq (w : Triple→ℚ) : pick3Cached w=pick3 w := by
  unfold pick3Cached pick3
  dsimp only
  rw [cachedCorrect]

@[simp] theorem pick2Cached_eq (w : Pair→ℚ) : pick2Cached w=pick2 w := by
  unfold pick2Cached pick2
  dsimp only
  rw [cachedCorrect]

#print axioms cachedCorrect
end BurningVerified.Symbolic.Refute.ReducedScan
