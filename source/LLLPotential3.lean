import LLLShears3
set_option maxHeartbeats 4100000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def prefixPotential (a b : Q3) : ℚ := sqQ3 a*sqQ3 (cross a b)

theorem potential_pos (a b c : Q3) (D : volume a b c≠0) : 0<prefixPotential a b := by
  unfold prefixPotential
  have E := crossGram₂ a b c D
  rw [E]
  obtain ⟨A,B,_⟩ := gramRegular a b c D
  exact mul_pos A (mul_pos A B)

theorem potential_shear (a b : Q3) (k : ℚ) :
    prefixPotential a (subtractMultiple b k a)=prefixPotential a b := by
  unfold prefixPotential sqQ3 cross subtractMultiple
  ring

theorem swap₁₂_decreases (a b c : Q3) (D : volume a b c≠0)
    (S : let m := (exactGram3 a b c).metric; m.g₂<(3/4-m.m₁₂^2)*m.g₁) :
    prefixPotential b a<3/4*prefixPotential a b := by
  let g := (exactGram3 a b c).metric
  have A : sqQ3 a = g.g₁ := rfl
  have E : sqQ3 b = g.m₁₂^2*g.g₁+g.g₂ := sqGram_b a b c D
  change g.g₂<(3/4-g.m₁₂^2)*g.g₁ at S
  have I : sqQ3 b<3/4*sqQ3 a := by rw [A,E]; linarith only [S]
  have N : 0<sqQ3 (cross a b) := by
    rw [crossGram₂ a b c D]
    exact mul_pos (gramRegular a b c D).1 (gramRegular a b c D).2.1
  have T : sqQ3 (cross b a)=sqQ3 (cross a b) := by
    unfold sqQ3 cross
    ring
  unfold prefixPotential
  rw [T,← mul_assoc]
  exact mul_lt_mul_of_pos_right I N

theorem swap₂₃_decreases (a b c : Q3) (D : volume a b c≠0)
    (S : let m := (exactGram3 a b c).metric; m.g₃<(3/4-m.m₂₃^2)*m.g₂) :
    prefixPotential a c<3/4*prefixPotential a b := by
  let g := (exactGram3 a b c).metric
  change g.g₃<(3/4-g.m₂₃^2)*g.g₂ at S
  have T : g.g₃+g.m₂₃^2*g.g₂ < 3/4*g.g₂ := by linarith only [S]
  have U := mul_lt_mul_of_pos_left T (gramRegular a b c D).1
  have V := mul_lt_mul_of_pos_left U (show 0<sqQ3 a from (gramRegular a b c D).1)
  unfold prefixPotential
  rw [crossGram₃ a b c D,crossGram₂ a b c D]
  change sqQ3 a*(g.g₁*(g.g₃+g.m₂₃^2*g.g₂))<3/4*(sqQ3 a*(g.g₁*g.g₂))
  change sqQ3 a*(g.g₁*(g.g₃+g.m₂₃^2*g.g₂))<sqQ3 a*(g.g₁*(3/4*g.g₂)) at V
  nlinarith only [V]

theorem subZ3_rat (a b : Z3) (k : ℤ) :
    rat3 (subZ3 a k b)=subtractMultiple (rat3 a) (k:ℚ) (rat3 b) := by
  apply extQ <;> simp [rat3,subZ3,subtractMultiple]

theorem transposeT_sub (T : Tet) (a b : Q3) (k : ℚ) :
    transposeT T (subtractMultiple a k b)=subtractMultiple (transposeT T a) k (transposeT T b) := by
  apply extQ <;> unfold transposeT dotQ subtractMultiple <;> ring

theorem det3_rat (a b c : Z3) : (zdet3 a b c:ℚ)=volume (rat3 a) (rat3 b) (rat3 c) := by
  unfold rat3 zdet3 volume dotQ cross
  push_cast
  rfl

theorem transpose_vol (T : Tet) (a b c : Q3) :
    volume (transposeT T a) (transposeT T b) (transposeT T c)=T.det*volume a b c := by
  unfold transposeT Tet.det volume dotQ cross
  ring

def col₁ (T : Tet) (U : Basis3) : Q3 := transposeT T (rat3 U.u)
def col₂ (T : Tet) (U : Basis3) : Q3 := transposeT T (rat3 U.v)
def col₃ (T : Tet) (U : Basis3) : Q3 := transposeT T (rat3 U.w)

theorem cols_volume_ne (T : Tet) (U : Basis3) (D : T.det≠0) (V : U.Unimodular) :
    volume (col₁ T U) (col₂ T U) (col₃ T U)≠0 := by
  have E : (U.det:ℚ)≠0 := by
    rcases V with V|V <;> simp [V]
  unfold col₁ col₂ col₃
  rw [transpose_vol,← det3_rat]
  exact mul_ne_zero D E

theorem det_shear₂ (U : Basis3) (q : ℤ) :
    ({U with v:=subZ3 U.v q U.u} : Basis3).det=U.det := by
  unfold Basis3.det subZ3 zdet3
  dsimp only
  ring

theorem det_shear₃₂ (U : Basis3) (q : ℤ) :
    ({U with w:=subZ3 U.w q U.v} : Basis3).det=U.det := by
  unfold Basis3.det subZ3 zdet3
  dsimp only
  ring

theorem det_shear₃₁ (U : Basis3) (q : ℤ) :
    ({U with w:=subZ3 U.w q U.u} : Basis3).det=U.det := by
  unfold Basis3.det subZ3 zdet3
  dsimp only
  ring

theorem det_swap₁₂ (U : Basis3) : (⟨U.v,U.u,U.w⟩ : Basis3).det= -U.det := by
  unfold Basis3.det zdet3
  dsimp only
  ring

theorem det_swap₂₃ (U : Basis3) : (⟨U.u,U.w,U.v⟩ : Basis3).det= -U.det := by
  unfold Basis3.det zdet3
  dsimp only
  ring

#print axioms swap₁₂_decreases
#print axioms swap₂₃_decreases
#print axioms cols_volume_ne
end BurningVerified.Symbolic.Refute.Spatial
