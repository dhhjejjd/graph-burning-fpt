import ScheduleCount
import LeafBandClosure
set_option maxHeartbeats 3400000
namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix

def scheduleBudget (a : Nat) := feeAlphabet a^(5*a)

theorem scheduleBudget_mono {a b : Nat} (A : 1≤a) (H : a≤b) :
    scheduleBudget a≤scheduleBudget b := by
  have X : 0<feeAlphabet b := by
    have B : 0<b := by omega
    unfold feeAlphabet
    positivity
  exact (Nat.pow_le_pow_left (feeAlphabet_mono H) _).trans
    (Nat.pow_le_pow_right X (Nat.mul_le_mul_left _ H))

theorem linear_leaf_matrix_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      (∀ u v, C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m,
        (matrices C m).length≤scheduleBudget (21*maxLeaves G+2) ∧
        ((∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
          ∃ A∈matrices C m, ∃ xs, check A xs=true) := by
  obtain ⟨h,c,C,iso,P,B,E,S⟩ := linear_corridor_connected G conn
  have J : C.longCount = Thin.dim C := by
    simpa using Fintype.card_congr (toAbstract C).symm
  refine ⟨h,c,C,iso,E,?_⟩
  intro m
  refine ⟨(matrices_count_explicit C m).trans (scheduleBudget_mono (by omega) (by omega)),?_⟩
  exact (S m).trans ((band_affine_iff C).trans (matrices_exact C m).symm)

#print axioms linear_leaf_matrix_count
end BurningVerified.LeafBounds
