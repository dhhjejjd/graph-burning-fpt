import ThinConservation
import AutoCounts

namespace BurningVerified.Named
open Symbolic Corridors LeafBounds SimpleGraph

/-- This statement is about the actual executable compression, not the
    existentially chosen corridor model of the earlier theorem. -/
theorem RawInput.thinActualBounds (A : RawInput) (H : 0<A.names.size)
    (conn : A.simpleGraph.Connected) :
    let P := A.compactAuto H
    P.h≤markBound (maxLeaves A.simpleGraph) ∧
    P.net.shortComponents≤P.h ∧
    ∀ ir : ∀ x, ¬P.net.Edge x x,
      Thin.dim P.net+(P.net.nativeMarkLeaves ir).card≤
        maxLeaves A.simpleGraph+(P.net.shortComponents-1) := by
  let P := A.compactAuto H
  have S := A.compress_bounds H conn
  refine ⟨S.1,P.net.shortComponents_le,?_⟩
  intro ir
  let I : P.net.fullGraph ir ≃g A.simpleGraph :=
    ⟨A.autoEquiv H,(A.autoEquiv_edges H _ _).symm⟩
  have R := P.net.longCount_native_shortComponents ir (I.connected_iff.mpr conn)
  rw [maxLeaves_graphIso I] at R
  simpa [Thin.dim,longIds_length] using R

theorem RawInput.thinActualCases (A : RawInput) (H : 0<A.names.size) :
    let P := A.compactAuto H
    A.thinMatrices.length=((List.range (P.h+1)).map fun q =>
      (P.h+Thin.dim P.net)^q*(Nat.factorial (Thin.dim P.net)*(Thin.dim P.net+1))).sum := by
  rw [RawInput.thinMatrices,dif_pos H,Thin.matrices_length,Thin.choices_length]

def thinCaseBound (L : ℕ) : ℕ :=
  let h := markBound L
  let p := L+h
  (h+1)*((h+p+1)^h*(Nat.factorial p*(p+1)))

private theorem sum_list_le_mul {α : Type*} (xs : List α) (f : α→ℕ) (B : ℕ)
    (H : ∀ x∈xs,f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs I =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add (H a (by simp)) (I (fun x X => H x (by simp [X])))).trans_eq (Nat.add_comm _ _)

theorem RawInput.thinCaseBound_ok (A : RawInput) (H : 0<A.names.size)
    (conn : A.simpleGraph.Connected) :
    A.thinMatrices.length≤thinCaseBound (maxLeaves A.simpleGraph) := by
  let P := A.compactAuto H
  let L := maxLeaves A.simpleGraph
  let h := markBound L
  let p := L+h
  have ir : ∀ x, ¬P.net.Edge x x := fun x E => A.irrefl _ ((A.autoEquiv_edges H x x).mp E)
  have ⟨A0,S,D⟩ := A.thinActualBounds H conn
  have U : P.h≤h := A0
  have W : Thin.dim P.net≤p := by
    have K := D ir
    change P.net.shortComponents≤P.h at S
    change Thin.dim P.net+(P.net.nativeMarkLeaves ir).card≤L+(P.net.shortComponents-1) at K
    change Thin.dim P.net≤L+h
    omega
  have K := A.thinActualCases H
  dsimp only at K
  rw [K]
  have Each (q : ℕ) (M : q∈List.range (P.h+1)) :
      (P.h+Thin.dim P.net)^q*(Nat.factorial (Thin.dim P.net)*(Thin.dim P.net+1))
        ≤ (h+p+1)^h*(Nat.factorial p*(p+1)) := by
    have N : q≤h := by have V := List.mem_range.mp M; omega
    have Pos : 0<h+p+1 := by omega
    have A1 := Nat.pow_le_pow_left (Nat.add_le_add U W |>.trans (Nat.le_succ _)) q
    have B1 := Nat.pow_le_pow_right Pos N
    have C1 := Nat.factorial_le W
    exact Nat.mul_le_mul (A1.trans B1) (Nat.mul_le_mul C1 (by omega))
  have E := sum_list_le_mul _ _ _ Each
  rw [List.length_range] at E
  exact E.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ U))

/-- Debugging and proof search can select a raw input branch without
    constructing the other sparse systems. -/
def RawInput.selectThin (A : RawInput) (j : ℕ) : Option Numbered :=
  if H : 0<A.names.size then Thin.select (A.compactAuto H).net A.m j
  else if j=0 then some ⟨0,[]⟩ else none

theorem RawInput.selectThin_exact (A : RawInput) (j : ℕ) :
    A.selectThin j=A.thinMatrices[j]? := by
  by_cases H : 0<A.names.size
  · simp [RawInput.selectThin,RawInput.thinMatrices,H,Thin.select_exact]
  · cases j <;> simp [RawInput.selectThin,RawInput.thinMatrices,H]

#print axioms RawInput.selectThin_exact
#print axioms RawInput.thinActualBounds
#print axioms RawInput.thinActualCases
#print axioms RawInput.thinCaseBound_ok
end BurningVerified.Named
