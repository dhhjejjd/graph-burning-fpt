import WindowPropose
import DirectionSplit
set_option maxHeartbeats 1700000
namespace BurningVerified.Symbolic.Refute.Transport

def triangle : Numbered :=
  ⟨2,[⟨[(0,-10)],-1⟩,⟨[(1,-10)],-1⟩,⟨[(0,10),(1,10)],19⟩]⟩

def triangleA (i : Fin 2) : ℤ := if i.val=0 then 1 else 0

def triangleWindow : Option Proof := autoWindow triangleA triangle.rows 1 1

#print axioms autoWindow_sound

end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.Symbolic.Refute.Fourier
open Transport

theorem triangleScope : wellScoped triangle.width triangle.rows := by
  intro r R t T
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at T
  · subst t; decide
  · subst t; decide
  · rcases T with rfl|rfl <;> decide

def xy (x y : ℚ) (i : ℕ) : ℚ := if i=0 then x else y

theorem triangleWitness (x y : ℚ) (X : (1:ℚ)/10≤x) (Y : (1:ℚ)/10≤y)
    (Z : x+y≤(19:ℚ)/10) : System (xy x y) triangle.rows := by
  intro r R
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl <;> norm_num [Holds,lin,xy] <;> linarith

theorem lin_two (ts : List (Term ℕ)) (S : ∀ t∈ts,t.1<2) (v : ℕ→ℚ) :
    lin v ts=(coeff 0 ts:ℚ)*v 0+(coeff 1 ts:ℚ)*v 1 := by
  induction ts with
  | nil => simp [lin,coeff]
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    have T : i<2 := S (i,a) (by simp)
    have U : ∀ t∈ts,t.1<2 := fun x R=>S x (List.mem_cons_of_mem _ R)
    have E : i=0 ∨ i=1 := by omega
    change lin v ([(i,a)]++ts)= (coeff 0 ([(i,a)]++ts):ℚ)*v 0+
      (coeff 1 ([(i,a)]++ts):ℚ)*v 1
    rw [lin_append,coeff_append,coeff_append,ih U,Int.cast_add,Int.cast_add]
    rcases E with rfl|rfl <;> simp [coeff,lin] <;> ring

/-- The whole rational triangle cannot fit in a single open unit slab
    in any integral direction. The three vertex evaluations suffice as proof. -/
theorem triangle_no_direction (ts : List (Term ℕ)) (S : ∀ t∈ts,t.1<triangle.width) :
    ¬∃ p,proposeDirection triangle ts=some p := by
  intro H
  obtain ⟨k,K⟩ := (proposeDirection_exact _ _ triangleScope S).mp H
  have X := K _ (triangleWitness (1/10) (1/10) (by norm_num) (by norm_num) (by norm_num))
  have Y := K _ (triangleWitness (18/10) (1/10) (by norm_num) (by norm_num) (by norm_num))
  have Z := K _ (triangleWitness (1/10) (18/10) (by norm_num) (by norm_num) (by norm_num))
  rw [lin_two ts S] at X Y Z
  norm_num [xy] at X Y Z
  have a0 : (-(1:ℚ)) < (coeff 0 ts:ℚ) := by linarith [X.2,Y.1]
  have a1 : (coeff 0 ts:ℚ)<1 := by linarith [X.1,Y.2]
  have b0 : (-(1:ℚ)) < (coeff 1 ts:ℚ) := by linarith [X.2,Z.1]
  have b1 : (coeff 1 ts:ℚ)<1 := by linarith [X.1,Z.2]
  have AZ : coeff 0 ts=0 := by
    have L : (-1:ℤ)<coeff 0 ts := by exact_mod_cast a0
    have U : coeff 0 ts<1 := by exact_mod_cast a1
    omega
  have BZ : coeff 1 ts=0 := by
    have L : (-1:ℤ)<coeff 1 ts := by exact_mod_cast b0
    have U : coeff 1 ts<1 := by exact_mod_cast b1
    omega
  rw [AZ,BZ] at X
  norm_num at X
  have L : k<0 := by exact_mod_cast X.1
  have U : 0<k+1 := by exact_mod_cast X.2
  omega

def triangleDirect : Proof :=
  .split [(0,1)] 0 (.close [(0,10),(1,1)])
    (.split [(0,1)] 1 (.cut [(3,1)] 10 (.close [(0,10),(2,10),(5,1)]))
      (.close [(0,10),(3,1),(4,1)]))

theorem triangle_checked : checkNumbered triangle triangleDirect=true := rfl
#eval (triangleWindow.map (checkNumbered triangle)).getD false

#print axioms triangle_no_direction
end BurningVerified.Symbolic.Refute.Fourier
