import FourierWitness
import FourierClose
import FourierProducer
import IntegerAffineSlice

namespace BurningVerified.Symbolic.Refute.Fourier

def halfMatrix (b : ℕ) : Numbered :=
  addBox ⟨2,[⟨[(0,2),(1,-2)],1⟩,⟨[(0,-2),(1,2)],-1⟩]⟩ (fun _ => b)

theorem half_rational (b : ℕ) (H : 1≤b) :
    RationalFeasible (halfMatrix b).rows := by
  refine ⟨fun i => if i=0 then 1/2 else 0,?_⟩
  intro r R
  have B : (1:ℚ)≤b := by exact_mod_cast H
  simp only [halfMatrix,addBox,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with (rfl|rfl)|R
  · norm_num [Holds,lin]
  · norm_num [Holds,lin]
  · unfold boxRows at R
    obtain ⟨j,J,V⟩ := List.mem_flatMap.mp R
    rcases List.mem_cons.mp V with rfl|V
    · simp only [lowerRow,Holds,lin,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.cast_neg,Int.cast_one,Int.cast_natCast,add_zero]
      split <;> linarith
    · obtain rfl := List.mem_singleton.mp V
      simp only [upperRow,Holds,lin,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.cast_one,Int.cast_natCast,add_zero]
      split <;> linarith

def halfProof : Proof :=
  .cut [(0,1)] 2 (.cut [(2,1)] 2 (.close [(0,1),(1,1)]))

theorem halfProof_checked (b : ℕ) : checkNumbered (halfMatrix b) halfProof=true := by
  rfl

theorem half_no_integer (b : ℕ) : ¬∃ xs, check (halfMatrix b) xs=true :=
  checkNumbered_sound _ _ (halfProof_checked b)

theorem half_not_one_leaf (b : ℕ) (B : 1≤b) :
    ¬∃ us,checkNumbered (halfMatrix b) (.close us)=true := by
  have S : wellScoped (halfMatrix b).width (halfMatrix b).rows := by
    apply scoped_addBox
    intro r R t T
    simp only [List.mem_cons,List.not_mem_nil,or_false] at R
    rcases R with rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at T
    all_goals rcases T with rfl|rfl <;> decide
  intro H
  exact (rational_no_iff_close _ S).mpr H (half_rational b B)

theorem half_general_split_checked (b : ℕ) :
    checkNumbered (halfMatrix b)
      (exactEquationProof [(0,2),(1,-2)] 1 2 0 1)=true := by
  rfl

def runSmoke : Bool :=
  let A := halfMatrix (10^40)
  rationalDecide A.width A.rows &&
  match certifiedWithCuts 100 A with
  | some (.split t b p q) => checkNumbered A (.split t b p q)
  | some _ => false
  | none => false

def duplicatedColumnsSmoke : Bool :=
  let A : Numbered := ⟨1,[⟨[(0,1),(0,1)],1⟩,⟨[(0,-2)],-3⟩]⟩
  !rationalDecide A.width A.rows &&
    match completeProducer A with
    | some p => checkNumbered A p
    | none => false

example : duplicatedColumnsSmoke=true := by decide

#eval duplicatedColumnsSmoke
#eval runSmoke

#print axioms half_rational
#print axioms halfProof_checked
#print axioms half_not_one_leaf
#print axioms half_general_split_checked
end BurningVerified.Symbolic.Refute.Fourier
