import LeafSchedule
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.FastMatrix

theorem numbered_width_card {ι : Type*} [DecidableEq ι] [Fintype ι]
    (rs : List (SparseRow ι)) : (toNumbered rs).width≤Fintype.card ι := by
  have N : (labels rs).Nodup := dedup_nodup _
  change (labels rs).length≤Fintype.card ι
  rw [← List.toFinset_card_of_nodup N]
  exact Finset.card_le_univ _

theorem schedule_q_le {G : Corridors (Fin h) (Fin c)} {m : Nat} {s : System G}
    (S : s∈schedule G m) : s.1≤h := by
  simp only [schedule,List.mem_flatMap,List.mem_map] at S
  obtain ⟨q,Q,tag,_,order,_,C,_,D,_,rfl⟩ := S
  exact (Nat.lt_succ_iff.mp (List.mem_range.mp Q)).trans (min_le_left _ _)

theorem matrix_actual_width {G : Corridors (Fin h) (Fin c)} {m : Nat} {A : Numbered}
    (M : A∈matrices G m) : A.width≤2*h+3*Thin.dim G := by
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp M
  have H := numbered_width_card (compileSystem s.2)
  rw [LeafBounds.bandVar_count] at H
  have K := schedule_q_le S
  change (toNumbered (compileSystem s.2)).width≤_
  omega

#print axioms matrix_actual_width
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix

theorem leaf_matrix_reduction_with_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      (∀ u v, C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m,
        (matrices C m).length≤scheduleBudget (21*maxLeaves G+2) ∧
        (∀ A∈matrices C m,A.width≤63*maxLeaves G+3) ∧
        ((∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
          ∃ A∈matrices C m, ∃ xs, check A xs=true) := by
  obtain ⟨h,c,C,iso,P,B,E,S⟩ := linear_corridor_connected G conn
  have J : C.longCount=Thin.dim C := by simpa using Fintype.card_congr (toAbstract C).symm
  refine ⟨h,c,C,iso,E,?_⟩
  intro m
  refine ⟨(matrices_count_explicit C m).trans (scheduleBudget_mono (by omega) (by omega)),?_,?_⟩
  · intro A M
    have H := matrix_actual_width M
    omega
  · exact (S m).trans ((band_affine_iff C).trans (matrices_exact C m).symm)

#print axioms leaf_matrix_reduction_with_bounds
end BurningVerified.LeafBounds
