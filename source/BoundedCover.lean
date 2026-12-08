import AdaptiveOptimal

namespace BurningVerified.Named
open Lean HistoryEngine Volume

def RawInput.solveExactFour (A : RawInput) : Option PairNamesData :=
  if A.pairBlocks 3 Finset.univ then (A.solveBounded 4).map (fun ns => ⟨4,ns,.all⟩) else none

theorem RawInput.solveExactFour_checked (A : RawInput) (D : PairNamesData)
    (H : A.solveExactFour=some D) :
    D.rounds=4 ∧ ∃ W, checkPairNames A D=.ok W := by
  unfold RawInput.solveExactFour at H
  split at H
  · rename_i P
    cases S : A.solveBounded 4 with
    | none => simp [S] at H
    | some ns =>
      rw [S] at H
      obtain rfl := Option.some.inj H
      have U := A.solveBounded_checked 4 ns S
      refine ⟨rfl,?_⟩
      simp only [checkPairNames,RawInput.volumeTarget,Bind.bind,Except.bind]
      rw [dif_pos (show A.pairBlocks (4-1) Finset.univ=true from P),dif_pos U]
      exact ⟨_,rfl⟩
  · contradiction

theorem RawInput.solveExactFour_spec (A : RawInput) :
    (∃ D, A.solveExactFour=some D) ↔ A.burningNumber=4 := by
  constructor
  · rintro ⟨D,H⟩
    obtain ⟨N,W,_⟩ := A.solveExactFour_checked D H
    exact W.number.symm.trans N
  · intro E
    obtain ⟨_,⟨i,W⟩,_,K⟩ := verifyHybrid_complete A
    change i=A.burningNumber at K
    rw [E] at K
    subst i
    have L := A.pairBlocks_three.mpr (W.lower 3 (by decide))
    obtain ⟨ss,_,_,P,Q⟩ := W.history
    have B : burns A 4 := ⟨4,by decide,_,P,Q⟩
    cases S : A.solveBounded 4 with
    | none => exact ((A.solveBounded_empty_iff 4).mp S B).elim
    | some ns =>
      exact ⟨⟨4,ns,.all⟩,by simp [RawInput.solveExactFour,L,S]⟩

theorem RawInput.solveExactFour_json (A : RawInput) (D : PairNamesData)
    (H : A.solveExactFour=some D) :
    ∃ W : Sigma (CompactOptimalChecked A), verify34 A (writePairNames D)=.ok W ∧ W.1=4 := by
  obtain ⟨E,W,V⟩ := A.solveExactFour_checked D H
  refine ⟨⟨D.rounds,W⟩,?_,E⟩
  have K : (writePairNames D).getObjVal? "kind"=.ok (.str "optimal-pair-names") := rfl
  simp only [verify34,K,verify33,verifyPairNames,readPairNames_write,V,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

#print axioms RawInput.solveBounded_checked
#print axioms RawInput.solveBounded_empty_iff
#print axioms RawInput.solveExactFour_spec
#print axioms RawInput.solveExactFour_json
end BurningVerified.Named
