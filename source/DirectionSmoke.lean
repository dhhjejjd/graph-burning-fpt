import DirectionSplit
import FourierSmoke
import HullWitnessSmoke
set_option maxHeartbeats 1400000

namespace BurningVerified.Symbolic.Refute.Fourier

theorem half_scope (b : ℕ) : wellScoped (halfMatrix b).width (halfMatrix b).rows := by
  apply scoped_addBox
  intro r R t T
  simp only [List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at T
  all_goals rcases T with rfl|rfl <;> decide

private theorem half_family (b : ℕ) (B : 1≤b) (s : ℚ)
    (S : -(1:ℚ)/2≤s) (T : s≤0) :
    System (fun i=>if i=0 then s+1/2 else s) (halfMatrix b).rows := by
  intro r R
  have W : (1:ℚ)≤b := by exact_mod_cast B
  simp only [halfMatrix,addBox,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with (rfl|rfl)|R
  · norm_num [Holds,lin]
    linarith
  · norm_num [Holds,lin]
    linarith
  · unfold boxRows at R
    obtain ⟨j,J,U⟩ := List.mem_flatMap.mp R
    rcases List.mem_cons.mp U with rfl|U
    · simp only [lowerRow,Holds,lin,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.cast_neg,Int.cast_one,Int.cast_natCast,add_zero]
      split <;> linarith
    · obtain rfl := List.mem_singleton.mp U
      simp only [upperRow,Holds,lin,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.cast_one,Int.cast_natCast,add_zero]
      split <;> linarith

theorem half_no_coordinate (b : ℕ) (B : 1≤b) (j : ℕ) (J : j<2) :
    ¬∃ p,proposeCoordinate (halfMatrix b) j=some p := by
  intro H
  obtain ⟨k,K⟩ := (proposeCoordinate_exact (halfMatrix b) j (half_scope b) J).mp H
  have A : j=0 ∨ j=1 := by omega
  rcases A with rfl|rfl
  · have V := K _ (half_family b B (-(1:ℚ)/2) (by norm_num) (by norm_num))
    norm_num at V
    have E : k<0 := by exact_mod_cast V.1
    have S : 0<k+1 := by exact_mod_cast V.2
    omega
  · have V := K _ (half_family b B 0 (by norm_num) (by norm_num))
    norm_num at V
    have E : k<0 := by exact_mod_cast V.1
    have S : 0<k+1 := by exact_mod_cast V.2
    omega

def oblique : List (Term ℕ) := [(0,1),(1,-1)]

theorem half_oblique (b : ℕ) : ∃ p,proposeDirection (halfMatrix b) oblique=some p := by
  apply (proposeDirection_exact _ _ (half_scope b) ?_).mpr
  · refine ⟨0,fun v V=>?_⟩
    have X := V _ (show (⟨[(0,2),(1,-2)],1⟩ : Row)∈(halfMatrix b).rows from by
      simp [halfMatrix,addBox])
    have Y := V _ (show (⟨[(0,-2),(1,2)],-1⟩ : Row)∈(halfMatrix b).rows from by
      simp [halfMatrix,addBox])
    norm_num [oblique,Holds,lin] at X Y ⊢
    constructor <;> linarith
  · intro t T
    simp only [oblique,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl <;> simp [halfMatrix,addBox]

#print axioms half_no_coordinate
#print axioms half_oblique
end BurningVerified.Symbolic.Refute.Fourier
