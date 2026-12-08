import PlanarTriangle
import PlanarUnimodular
set_option maxHeartbeats 3400000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def transposeQ (T : Tri) (c : Z2) : Q2 :=
  (linZQ c (triVector1 T),linZQ c (triVector2 T))

def transposeCol₁ (T : Tri) : Q2 := ((triVector1 T).1,(triVector2 T).1)
def transposeCol₂ (T : Tri) : Q2 := ((triVector1 T).2,(triVector2 T).2)

theorem denom4_pos (a b : Q2) : 0<denom4 a b :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.1.den_pos a.2.den_pos) b.1.den_pos) b.2.den_pos

theorem scaleQ_exact (d : ℕ) (q : ℚ) (D : q.den∣d) : (scaleQ d q:ℚ)=(d:ℚ)*q := by
  have H : ((d/q.den:ℕ):ℚ)*(q.den:ℚ)=(d:ℚ) := by exact_mod_cast Nat.div_mul_cancel D
  calc
    _=(q.num:ℚ)*((d/q.den:ℕ):ℚ) := by rw [scaleQ,Int.cast_mul,Int.cast_natCast]
    _=((d/q.den:ℕ):ℚ)*(q.num:ℚ) := by ring
    _=((d/q.den:ℕ):ℚ)*((q.den:ℚ)*(q.num:ℚ)/(q.den:ℚ)) := by
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
    _= (d:ℚ)*q := by
      rw [mul_div_assoc,Rat.num_div_den,← mul_assoc,H]

theorem denom_divs (a b : Q2) :
    a.1.den∣denom4 a b ∧ a.2.den∣denom4 a b ∧ b.1.den∣denom4 a b ∧ b.2.den∣denom4 a b := by
  unfold denom4
  exact ⟨⟨a.2.den*b.1.den*b.2.den,by ring⟩,
    ⟨a.1.den*b.1.den*b.2.den,by ring⟩,
    ⟨a.1.den*a.2.den*b.2.den,by ring⟩,
    ⟨a.1.den*a.2.den*b.1.den,by ring⟩⟩

def metricScale (T : Tri) := denom4 (transposeCol₁ T) (transposeCol₂ T)
def metricCol₁ (T : Tri) := toZ (metricScale T) (transposeCol₁ T)
def metricCol₂ (T : Tri) := toZ (metricScale T) (transposeCol₂ T)
def metricFrame (T : Tri) := gauss (Frame.initial (metricCol₁ T) (metricCol₂ T))

theorem metric_cols (T : Tri) :
    ((metricCol₁ T).1:ℚ)=(metricScale T:ℚ)*(triVector1 T).1 ∧
    ((metricCol₁ T).2:ℚ)=(metricScale T:ℚ)*(triVector2 T).1 ∧
    ((metricCol₂ T).1:ℚ)=(metricScale T:ℚ)*(triVector1 T).2 ∧
    ((metricCol₂ T).2:ℚ)=(metricScale T:ℚ)*(triVector2 T).2 := by
  obtain ⟨A,B,C,D⟩ := denom_divs (transposeCol₁ T) (transposeCol₂ T)
  exact ⟨scaleQ_exact _ _ A,scaleQ_exact _ _ B,scaleQ_exact _ _ C,scaleQ_exact _ _ D⟩

theorem metric_det (T : Tri) :
    (detZ (metricCol₁ T) (metricCol₂ T):ℚ)=(metricScale T:ℚ)^2*triDet T := by
  obtain ⟨A,B,C,D⟩ := metric_cols T
  unfold detZ triDet detQ
  push_cast
  rw [A,B,C,D]
  ring

theorem metric_det_ne (T : Tri) (D : triDet T≠0) :
    detZ (metricCol₁ T) (metricCol₂ T)≠0 := by
  intro E
  have H := metric_det T
  rw [E,Int.cast_zero] at H
  have P : 0<(metricScale T:ℚ) := by exact_mod_cast denom4_pos (transposeCol₁ T) (transposeCol₂ T)
  exact (mul_ne_zero (pow_ne_zero _ P.ne') D) H.symm

theorem scaled_vec_metric (T : Tri) (z : Z2) :
    ((zcomb (metricCol₁ T) (metricCol₂ T) z).1:ℚ)=(metricScale T:ℚ)*(transposeQ T z).1 ∧
    ((zcomb (metricCol₁ T) (metricCol₂ T) z).2:ℚ)=(metricScale T:ℚ)*(transposeQ T z).2 := by
  obtain ⟨A,B,C,D⟩ := metric_cols T
  constructor <;> unfold zcomb transposeQ linZQ <;> push_cast
  · rw [A,C]; ring
  · rw [B,D]; ring

def sqQ (p : Q2) : ℚ := p.1^2+p.2^2

theorem scaled_norm_metric (T : Tri) (z : Z2) :
    (sqZ (zcomb (metricCol₁ T) (metricCol₂ T) z):ℚ)=(metricScale T:ℚ)^2*sqQ (transposeQ T z) := by
  obtain ⟨A,B⟩ := scaled_vec_metric T z
  unfold sqZ dotZ sqQ
  push_cast
  rw [A,B]
  ring

theorem metric_width_form (T : Tri) (z : Z2) (x : Q2) (D : triDet T≠0) :
    linZQ z x = linZQ z T.first+dotQ (transposeQ T z) (coordinates T x) := by
  nth_rw 1 [← coordinates_roundtrip T x D]
  unfold triPoint moveQ dotQ transposeQ
  simp only [linZQ]
  ring

#print axioms metric_det_ne
#print axioms scaled_norm_metric
#print axioms metric_width_form
end BurningVerified.Symbolic.Refute.Planar
