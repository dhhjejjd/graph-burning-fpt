import FourierWitness
import FourierOrderedField
namespace BurningVerified.Symbolic.Refute.Fourier

def hullSmoke (M : ℕ) : Numbered :=
  ⟨2,[⟨[(0,1),(1,1)],1⟩,⟨[(0,1),(1,-1)],0⟩,⟨[(0,-3),(1,1)],-1⟩,
    lowerRow 0 0,upperRow 0 M,lowerRow 1 0,upperRow 1 M]⟩

def hullSmokeProof : Proof :=
  .split [(0,1)] 0 (.close [(0,2),(2,1),(3,1)]) (.close [(0,2),(1,1),(2,1)])

theorem hullSmoke_checked (M : ℕ) : checkNumbered (hullSmoke M) hullSmokeProof=true := by
  rfl

theorem hullSmoke_oppositeMiss (M : ℕ) : proposeOpposite (hullSmoke M)=none := by
  simp [proposeOpposite,hullSmoke,scaleGCD,canonical,normalize,addCoeff,lowerRow,upperRow,List.zipIdx]
  have G : ([(1,1),(0,-3)] : List (Term ℕ)).mergeSort (fun a b => decide (a.1≤b.1)) = [(0,-3),(1,1)] := by simp [List.mergeSort]
  simp [G]

theorem hullSmoke_rational (M : ℕ) (B : 1≤M) : RationalFeasible (hullSmoke M).rows := by
  refine ⟨fun _ => 1/2,?_⟩
  intro r R
  have H : (1:ℚ)≤M := by exact_mod_cast B
  simp only [hullSmoke,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Holds,lin,lowerRow,upperRow] <;> linarith

#print axioms hullSmoke_checked
#print axioms hullSmoke_oppositeMiss
#print axioms hullSmoke_rational
end BurningVerified.Symbolic.Refute.Fourier
