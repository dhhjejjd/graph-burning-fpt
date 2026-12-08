import ThinAccount

namespace BurningVerified.Named
open Symbolic HistoryIO Corridors
open scoped BigOperators

theorem RawInput.thinVertexCount (A : RawInput) (H : 0<A.names.size) :
    (A.compactAuto H).net.numberVertices=A.names.size := by
  have E := Fintype.card_congr (A.autoEquiv H)
  rw [card_vertex,Fintype.card_fin,Fintype.card_fin] at E
  unfold numberVertices
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  exact E

theorem RawInput.fireThin_exact (A : RawInput) (M : ModelCert) (limit : ℕ) :
    (∃ ns,A.fireThin M limit=.ok ns) ↔
    (A.names.size=0 ∨ (A.names.size≤limit ∧ A.m≤limit)) ∧
      ∃ F,A.thinMatrices[M.branch]?=some F ∧ check F M.values=true := by
  by_cases H : 0<A.names.size
  · rw [RawInput.fireThin,dif_pos H,RawInput.thinMatrices,dif_pos H]
    have Z : ¬A.names.size=0 := by omega
    rw [or_iff_right Z]
    have E := Compression.thinHistory_exact (A.compress H) M limit
    change (∃ ns,(A.compress H).thinHistory M limit=.ok ns) ↔ _
    rw [E]
    change (A.compactAuto H).net.numberVertices≤limit ∧ A.m≤limit ∧
      (∃ D,Thin.decode (A.compactAuto H).net A.m M.branch M.values=some D) ↔ _
    rw [A.thinVertexCount H,Thin.decode_exists_iff]
    exact and_assoc.symm
  · have Z : A.names.size=0 := by omega
    rw [RawInput.fireThin,dif_neg H,RawInput.thinMatrices,dif_neg H]
    by_cases J : M.branch=0
    · cases M.values <;> simp [Z,J,check]
    · simp [Z,J]

#print axioms RawInput.thinVertexCount
#print axioms RawInput.fireThin_exact
end BurningVerified.Named
