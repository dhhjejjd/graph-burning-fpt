import FastPair
import HybridWire

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine

structure PairNamesData where
  rounds : ℕ
  names : List String
  target : VolumeTarget

/-- Use the explicit raw names as upper witness. This paired certificate does
    not construct any corridor geometry or integer model on either side. -/
def checkPairNames (A : RawInput) (D : PairNamesData) :
    Except String (CompactOptimalChecked A D.rounds) := do
  let T ← A.volumeTarget D.target
  if L : A.pairBlocks (D.rounds-1) T=true then
    if U : (withBudget A D.rounds).checkNames D.names=true then
      pure ⟨fun _ => D.names,U,by
        intro j J W
        obtain ⟨t,K,h,P,Q⟩ := W
        exact A.pairBlocks_sound _ T L ⟨t,by omega,h,P,Q⟩⟩
    else throw "raw upper history did not pass"
  else throw "paired volume obstruction failed"

def writePairNames (D : PairNamesData) : Json :=
  Json.mkObj [("kind",toJson "optimal-pair-names"),("rounds",toJson D.rounds),
    ("names",namesJson D.names),("targets",targetJson D.target)]

def readPairNames (J : Json) : Except String PairNamesData := do
  let kind ← (← J.getObjVal? "kind").getStr?
  if kind="optimal-pair-names" then
    pure ⟨← natKey J "rounds",← parseNames (← J.getObjVal? "names"),
      ← readTarget (← J.getObjVal? "targets")⟩
  else throw "not a paired raw-name certificate"

theorem readPairNames_write (D : PairNamesData) : readPairNames (writePairNames D)=.ok D := by
  have K : (writePairNames D).getObjVal? "kind"=.ok (.str "optimal-pair-names") := rfl
  have R : natKey (writePairNames D) "rounds"=.ok D.rounds := rfl
  have N : (writePairNames D).getObjVal? "names"=.ok (namesJson D.names) := rfl
  have T : (writePairNames D).getObjVal? "targets"=.ok (targetJson D.target) := rfl
  cases D
  simp only [readPairNames,K,R,N,T,Json.getStr?,if_true,parseNames_namesJson,
    readTarget_json,Bind.bind,Except.bind,Pure.pure,Except.pure]

def verifyPairNames (A : RawInput) (J : Json) :
    Except String (Sigma (CompactOptimalChecked A)) := do
  let D ← readPairNames J
  let W ← checkPairNames A D
  pure ⟨D.rounds,W⟩

theorem verifyPairNames_sound (A : RawInput) (J : Json) (W : Sigma (CompactOptimalChecked A))
    (_E : verifyPairNames A J=.ok W) : W.1=A.burningNumber := W.2.number

/-- Pair checking is complete for optimal values three and four on *all*
    raw graphs. It uses a positive history, not a hint about the largest balls. -/
theorem verifyPairNames_complete_small (A : RawInput) (b : ℕ) (H : b=3 ∨ b=4) :
    (∃ J, ∃ (W : Sigma (CompactOptimalChecked A)), verifyPairNames A J=.ok W ∧ W.1=b)
      ↔ A.burningNumber=b := by
  constructor
  · rintro ⟨J,W,E,N⟩
    exact (verifyPairNames_sound A J W E).symm.trans N
  · intro E
    obtain ⟨_,⟨k,W⟩,_,K⟩ := verifyHybrid_complete A
    change k=A.burningNumber at K
    rw [E] at K
    subst k
    have L : A.pairBlocks (b-1) Finset.univ=true := by
      rcases H with rfl|rfl
      · exact A.pairBlocks_two.mpr (W.lower 2 (by decide))
      · exact A.pairBlocks_three.mpr (W.lower 3 (by decide))
    let D : PairNamesData := ⟨b,W.names (),.all⟩
    have X : ∃ V, checkPairNames A D=.ok V := by
      simp only [checkPairNames,D,RawInput.volumeTarget,Bind.bind,Except.bind]
      rw [dif_pos L,dif_pos W.legal]
      exact ⟨_,rfl⟩
    obtain ⟨V,X⟩ := X
    exact ⟨writePairNames D,⟨D.rounds,V⟩,by
      simp [verifyPairNames,readPairNames_write,X,Bind.bind,Except.bind,Pure.pure,Except.pure],rfl⟩

theorem verifyPairNames_complete_four (A : RawInput) :
    (∃ J, ∃ (W : Sigma (CompactOptimalChecked A)), verifyPairNames A J=.ok W ∧ W.1=4)
      ↔ A.burningNumber=4 :=
  verifyPairNames_complete_small A 4 (Or.inr rfl)

def verify33 (A : RawInput) (J : Json) :
    Except String (Sigma (CompactOptimalChecked A)) :=
  match J.getObjVal? "kind" with
  | .ok (.str "optimal-pair-names") => verifyPairNames A J
  | _ => verifyHybrid A J

theorem verify33_sound (A : RawInput) (J : Json) (W : Sigma (CompactOptimalChecked A))
    (_E : verify33 A J=.ok W) : W.1=A.burningNumber := W.2.number

theorem verify33_hybrid (A : RawInput) (D : HybridData) :
    verify33 A (writeHybrid D)=verifyHybrid A (writeHybrid D) := by
  obtain ⟨k,P,L⟩ := D
  cases L <;> rfl

#print axioms verify33_sound
#print axioms readPairNames_write
#print axioms verifyPairNames_sound
#print axioms verifyPairNames_complete_small
#print axioms verifyPairNames_complete_four
end BurningVerified.Named
