import NamedBudget
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace BurningVerified
variable {V : Type*} (G : SimpleGraph V)

/-- Forget our length index into an ordinary Mathlib walk; the length is
    carried in the codomain so it cannot be weakened in the bridge. -/
theorem Walk.toMathlib {u v : V} {k : ℕ} (p : Walk G.Adj u v k) :
    ∃ w : G.Walk u v, w.length=k := by
  induction p with
  | nil v => exact ⟨.nil,rfl⟩
  | step h _ ih =>
    obtain ⟨w,L⟩ := ih
    exact ⟨.cons h w,by simp [L]⟩

theorem mathlib_to_walk {u v : V} (w : G.Walk u v) : Walk G.Adj u v w.length := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .step h ih

/-- Reachable is essential: Mathlib's natural-valued dist is zero
    between different components. -/
theorem ball_iff_mathlib_dist (r : ℕ) (a b : V) :
    Ball G.Adj r a b ↔ G.Reachable a b ∧ G.dist a b≤r := by
  constructor
  · rintro ⟨k,K,p⟩
    obtain ⟨w,L⟩ := p.toMathlib G
    exact ⟨⟨w⟩,(G.dist_le w).trans (L.symm ▸ K)⟩
  · rintro ⟨R,D⟩
    obtain ⟨w,W⟩ := R.exists_walk_length_eq_dist
    exact ⟨_,W.symm ▸ D,mathlib_to_walk G w⟩

/-- Radius convention used in the conventional finite-indexed formulation:
    index i has radius m-i-1, written as a strict inequality. -/
def StandardCover (m : ℕ) : Prop :=
  ∃ ss : Fin m → V, ∀ v, ∃ i, G.Reachable (ss i) v ∧ G.dist (ss i) v < m-i.val

theorem legal_iff_standard (d : V) (m : ℕ) :
    (∃ t≤m, ∃ hs, Legal G.Adj t hs ∧ ∀ v, Burned G.Adj t hs v) ↔ StandardCover G m := by
  rw [legal_iff_cover d]
  constructor
  · rintro ⟨plan,P⟩
    refine ⟨fun i => plan i.val, fun v => ?_⟩
    obtain ⟨i,I,B⟩ := P v
    obtain ⟨R,D⟩ := (ball_iff_mathlib_dist G _ _ _).mp B
    exact ⟨⟨i,I⟩,R,by dsimp; omega⟩
  · rintro ⟨ss,S⟩
    let plan (i : ℕ) := if H : i<m then ss ⟨i,H⟩ else d
    refine ⟨plan,fun v => ?_⟩
    obtain ⟨i,R,D⟩ := S v
    have K : G.dist (ss i) v ≤ m-i.val-1 := by have := i.isLt; omega
    exact ⟨i.val,i.isLt,by simpa [plan,i.isLt] using
      (ball_iff_mathlib_dist G _ _ _).mpr ⟨R,K⟩⟩

namespace Named
theorem RawInput.standard_model_iff (A : RawInput) (H : 0<A.names.size) :
    (∃ M, (A.compress H).compact.accept M=true) ↔ StandardCover A.simpleGraph A.m :=
  (A.compress_complete H).trans (legal_iff_standard A.simpleGraph ⟨0,H⟩ A.m)

theorem RawInput.standard_clamped_model_iff (A : RawInput) (H : 0<A.names.size) :
    (∃ M, ((clamp A).compress H).compact.accept M=true) ↔ StandardCover A.simpleGraph A.m :=
  (clamp_model_iff A H).trans (legal_iff_standard A.simpleGraph ⟨0,H⟩ A.m)
end Named

#print axioms ball_iff_mathlib_dist
#print axioms legal_iff_standard
#print axioms Named.RawInput.standard_clamped_model_iff
end BurningVerified
