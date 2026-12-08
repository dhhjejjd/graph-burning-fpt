import WeightedVolume

namespace BurningVerified.Volume.StrictExample

/-- C6 with one pendant vertex at 0, plus two isolated vertices. -/
def edges : List (Fin 9 × Fin 9) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6)]

def edge (a b : Fin 9) : Bool := edges.contains (a,b) || edges.contains (b,a)
def E (a b : Fin 9) : Prop := edge a b=true

def mainComp : Finset (Fin 9) := {0,1,2,3,4,5,6}
def specialWeights (v : Fin 9) : ℕ :=
  if v∈({7,8} : Finset (Fin 9)) then 3
  else if v∈({2,3,4,6} : Finset (Fin 9)) then 1
  else 0

-- These are individual finite ball identities, not a search over target sets.
theorem ball0 : ballSet edge 0 2 = mainComp.erase 3 := by decide
theorem ball1 : ballSet edge 1 2 = mainComp.erase 4 := by decide
theorem ball5 : ballSet edge 5 2 = mainComp.erase 2 := by decide
theorem ball3 : ballSet edge 3 1 = ({2,3,4} : Finset (Fin 9)) := by decide
theorem outside : (Finset.univ : Finset (Fin 9))\mainComp = {7,8} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem weighted_numbers :
    weightedProfile edge specialWeights 3=[3,3,3] ∧
    weightMass specialWeights Finset.univ=10 := by decide

theorem weighted_rejects : ¬∃ t≤3, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  apply weightedObstruction edge (fun _ _ => Iff.rfl) specialWeights 3
  rw [weighted_numbers.1,weighted_numbers.2]
  decide

theorem cap_pos_of_mem (T : Finset (Fin 9)) (s : Fin 9) (I : s∈T) (r : ℕ) :
    1≤capacity edge T r := by
  have B : s∈ballSet edge s r :=
    (ballSet_exact edge (fun a b => (Iff.rfl : (edge a b=true)↔E a b)) ..).mpr
      (Ball.self E r s)
  have P := Finset.card_le_card (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨I,B⟩))
  simpa only [Finset.card_singleton] using P.trans (capacity_bound edge T r s)

theorem erased_ball_bound (T : Finset (Fin 9)) (u x : Fin 9)
    (B : ballSet edge u 2=mainComp.erase x) :
    ((T∩mainComp).erase x).card≤capacity edge T 2 := by
  apply (Finset.card_le_card ?_).trans (capacity_bound edge T 2 u)
  intro a A
  obtain ⟨Ne,H⟩ := Finset.mem_erase.mp A
  obtain ⟨Ta,Ma⟩ := Finset.mem_inter.mp H
  exact Finset.mem_inter.mpr ⟨Ta,by rw [B]; exact Finset.mem_erase.mpr ⟨Ne,Ma⟩⟩

/-- Analytic proof for every target set. Ball identities above are the only
    graph-specific calculations. The proof does not enumerate 2^9 subsets. -/
theorem every_unweighted_target_passes (T : Finset (Fin 9)) :
    T.card≤(profile edge T 3).sum := by
  let S := T∩mainComp
  have Rest : (T\mainComp).card≤2 := by
    have H : T\mainComp ⊆ (Finset.univ : Finset (Fin 9))\mainComp :=
      fun x X => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp X).2⟩
    have K := Finset.card_le_card H
    rw [outside] at K
    simpa using K
  have Total : (T\mainComp).card+S.card=T.card := Finset.card_sdiff_add_card_inter _ _
  have Sum : (profile edge T 3).sum=capacity edge T 0+capacity edge T 1+capacity edge T 2 := by
    rw [profile_exact]
    simp [List.range_succ,Nat.add_assoc]
  rw [Sum]
  by_cases Empty : T=∅
  · simp [Empty]
  obtain ⟨v,V⟩ := Finset.nonempty_iff_ne_empty.mpr Empty
  have C0 := cap_pos_of_mem T v V 0
  have C1 := cap_pos_of_mem T v V 1
  have C2 := cap_pos_of_mem T v V 2
  have Missing (u x : Fin 9) (B : ballSet edge u 2=mainComp.erase x)
      (X : x∉S) : S.card≤capacity edge T 2 := by
    simpa only [S,Finset.erase_eq_of_notMem X] using erased_ball_bound T u x B
  by_cases A : (2:Fin 9)∈S
  · by_cases B : (3:Fin 9)∈S
    · by_cases C : (4:Fin 9)∈S
      · have Z := erased_ball_bound T 0 3 ball0
        change (S.erase 3).card≤capacity edge T 2 at Z
        have W := Finset.card_erase_add_one B
        have H : ({2,3,4} : Finset (Fin 9)) ⊆ T := by
          intro x X
          simp only [Finset.mem_insert,Finset.mem_singleton] at X
          rcases X with rfl|rfl|rfl
          · exact (Finset.mem_inter.mp A).1
          · exact (Finset.mem_inter.mp B).1
          · exact (Finset.mem_inter.mp C).1
        have G : 3≤capacity edge T 1 := by
          have P := capacity_bound edge T 1 3
          rw [ball3,Finset.inter_eq_right.mpr H] at P
          simpa using P
        omega
      · have P := Missing 1 4 ball1 C
        omega
    · have P := Missing 0 3 ball0 B
      omega
  · have P := Missing 5 2 ball5 A
    omega

#print axioms weighted_rejects
#print axioms every_unweighted_target_passes

theorem mainComp_ball_three : ballSet edge 0 3 = mainComp := by decide

theorem four_suffices :
    ∃ t≤4, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  let plan (i : ℕ) : Fin 9 := if i=2 then 7 else if i=3 then 8 else 0
  apply legal_of_cover plan
  intro v
  by_cases H : v∈mainComp
  · have K : v∈ballSet edge 0 3 := by rwa [mainComp_ball_three]
    exact ⟨0,by decide,by simpa [plan] using
      (ballSet_exact (E:=E) edge (fun _ _ => Iff.rfl) 0 v 3).mp K⟩
  · have O : v ∈ (Finset.univ : Finset (Fin 9))\mainComp :=
      Finset.mem_sdiff.mpr ⟨by simp,H⟩
    rw [outside] at O
    simp only [Finset.mem_insert,Finset.mem_singleton] at O
    rcases O with rfl|rfl
    · exact ⟨2,by decide,by simpa [plan] using Ball.self E 1 7⟩
    · exact ⟨3,by decide,by simpa [plan] using Ball.self E 0 8⟩

#print axioms four_suffices
end BurningVerified.Volume.StrictExample
