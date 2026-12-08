import BallVolume

namespace BurningVerified.Volume.ConnectedExample

def raggedEdges : List (Fin 19 × Fin 19) :=
  [(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9),
    (0,10),(10,11),(11,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18)]

def edge (a b : Fin 19) : Bool := raggedEdges.contains (a,b) || raggedEdges.contains (b,a)
def E (a b : Fin 19) : Prop := edge a b=true
def tips : Finset (Fin 19) := {3,6,9,12}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem profiles :
    profile edge (Finset.univ : Finset (Fin 19)) 3=[1,11,15] ∧
    profile edge tips 3=[1,1,1] := by decide

theorem global_does_not_reject :
    (profile edge (Finset.univ : Finset (Fin 19)) 3).sum≥19 := by
  rw [profiles.1]; decide

theorem tips_reject :
    ¬∃ t≤3, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  apply target_obstruction edge (fun _ _ => Iff.rfl) tips 3
  rw [profiles.2]; decide

set_option maxRecDepth 10000 in
theorem all_within_three : ballSet edge 0 3=Finset.univ := by decide

theorem connected :
    ∀ a b, Ball E 6 a b := by
  intro a b
  have C (v : Fin 19) : Ball E 3 0 v := (ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp
    (by rw [all_within_three]; simp)
  obtain ⟨d,D,W⟩ := C a
  have Sym : Symmetric E := by intro x y H; simpa [E,edge,Bool.or_comm] using H
  have B : Ball E 3 a 0 := ⟨d,D,W.reverse Sym⟩
  exact B.join (C b)

theorem four_suffices :
    ∃ t≤4, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  apply legal_of_cover (fun _ => (0 : Fin 19))
  intro v
  refine ⟨0,by decide,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp ?_⟩
  change v∈ballSet edge 0 3
  rw [all_within_three]
  simp

#print axioms connected
#print axioms tips_reject
#print axioms four_suffices
end BurningVerified.Volume.ConnectedExample
