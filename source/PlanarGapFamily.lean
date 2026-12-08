import PlanarExactDirection
set_option maxHeartbeats 1900000
namespace BurningVerified.Symbolic.Refute.Planar

def gapTriangle (t h : ℚ) : List Q2 := [(0,t),(h,t+h),(-h,t+h)]

theorem gap_axis_value (t h : ℚ) (H : 0<h) :
    planarWidth (gapTriangle t h) (0,1)=h := by
  have E0 : linZQ (0,1) (0,t)=t := by simp [linZQ]
  have E1 : linZQ (0,1) (h,t+h)=t+h := by simp [linZQ]
  have E2 : linZQ (0,1) (-h,t+h)=t+h := by simp [linZQ]
  have Upper (p : Q2) (P : p∈gapTriangle t h) : t≤linZQ (0,1) p ∧ linZQ (0,1) p≤t+h := by
    simp only [gapTriangle,List.mem_cons,List.not_mem_nil,or_false] at P
    rcases P with rfl|rfl|rfl
    · rw [E0]; exact ⟨le_rfl,by linarith only [H]⟩
    · rw [E1]; exact ⟨by linarith only [H],le_rfl⟩
    · rw [E2]; exact ⟨by linarith only [H],le_rfl⟩
  obtain ⟨p,P,q,Q,R⟩ := width_attained (gapTriangle t h) (by simp [gapTriangle]) (0,1)
  have A := (Upper p P).1
  have B := (Upper q Q).2
  have C := (abs_le.mp (width_bounded_values (gapTriangle t h) (0,1) (h,t+h) (0,t)
    (by simp [gapTriangle]) (by simp [gapTriangle]))).2
  rw [E0,E1] at C
  linarith only [R,A,B,C]

theorem gap_nonvertical (t h : ℚ) (H : 0<h) (a : Z2) (A : a.1≠0) :
    2*h≤planarWidth (gapTriangle t h) a := by
  have Q := width_bounded_values (gapTriangle t h) a (h,t+h) (-h,t+h)
    (by simp [gapTriangle]) (by simp [gapTriangle])
  have X : linZQ a (h,t+h)-linZQ a (-h,t+h)=2*h*(a.1:ℚ) := by unfold linZQ; ring
  rw [X,abs_mul,abs_of_pos (by positivity : 0<2*h)] at Q
  have K : (1:ℤ)≤|a.1| := by have := abs_pos.mpr A; omega
  have J : (1:ℚ)≤|(a.1:ℚ)| := by exact_mod_cast K
  have T := mul_le_mul_of_nonneg_left J (by positivity : 0≤2*h)
  rw [mul_one] at T
  exact T.trans Q

theorem gap_minimum (t h : ℚ) (H : 0<h) (a : Z2) (A : a≠(0,0)) :
    h≤planarWidth (gapTriangle t h) a := by
  by_cases E : a.1=0
  · have Y : a.2≠0 := fun K=>A (Prod.ext E K)
    have Q := width_bounded_values (gapTriangle t h) a (h,t+h) (0,t)
      (by simp [gapTriangle]) (by simp [gapTriangle])
    have X : linZQ a (h,t+h)-linZQ a (0,t)=h*(a.2:ℚ) := by
      unfold linZQ
      rw [E]
      push_cast
      ring
    rw [X,abs_mul,abs_of_pos H] at Q
    have K : (1:ℤ)≤|a.2| := by have := abs_pos.mpr Y; omega
    have J : (1:ℚ)≤|(a.2:ℚ)| := by exact_mod_cast K
    have T := mul_le_mul_of_nonneg_left J H.le
    rw [mul_one] at T
    exact T.trans Q
  · exact (show h≤2*h by linarith only [H]).trans (gap_nonvertical t h H a E)

#print axioms gap_axis_value
#print axioms gap_minimum
end BurningVerified.Symbolic.Refute.Planar
