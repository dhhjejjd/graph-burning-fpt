import PlanDataHeight
set_option maxHeartbeats 4900000
namespace BurningVerified.Symbolic.Refute.Transport

theorem fullPlan_data_height {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (oracle : Numbered→Option (List ℤ)) (P : SplitPlan n) (I O J : ℕ)
    (E : fullPlan base C T oracle=some P)
    (U : ∀ i j,|C.inverse i j|≤((2^I:ℕ):ℚ))
    (V : ∀ i,|C.origin i|≤((2^O:ℕ):ℚ)) (W : T≤2^J) :
    (∀ i,fitsHeight ((n+1)+I+J) (P.dir i)) ∧
      ∀ k<P.levels,fitsHeight (2*(n+1)+I+O+2*J+2) (P.lo+(k:ℤ)) := by
  unfold fullPlan at E
  split at E
  · rename_i S
    obtain ⟨a,R,A⟩ := Option.bind_eq_some_iff.mp E
    dsimp only at A
    cases A
    have H := proposeAuxDirection_sound oracle C T a R
    simp only [checkSimplexBox,Bool.and_eq_true,checkAffineBox] at S
    have X := aux_normal_height C a T I J S.1.1.2.1 H U W
    refine ⟨X,?_⟩
    have Y := chart_data_level_height C a T ((n+1)+I+J) O J H X V W
    dsimp only at Y
    intro k K
    have E : 2*(n+1)+I+O+2*J+2=(n+1)+(n+1+I+J)+O+J+2 := by omega
    rw [E]
    exact Y k K
  · contradiction

theorem roundedTail_abs (l u k : ℚ) (D : 1≤k) (L : |l|≤k) (U : |u|≤k) :
    |((Fourier.ceilR l-1:ℤ):ℚ)|≤2*k ∧ |((u.floor+1:ℤ):ℚ)|≤2*k := by
  obtain ⟨A,G⟩ := abs_le.mp L
  obtain ⟨C,F⟩ := abs_le.mp U
  obtain ⟨R,S⟩ := Fourier.ceilR_sandwich l
  obtain ⟨P,Q⟩ := Fourier.floorR_sandwich u
  rw [Int.cast_sub,Int.cast_add,Int.cast_one,abs_le,abs_le]
  exact ⟨⟨by linarith only [D,A,S],by linarith only [D,G,R]⟩,
    ⟨by linarith only [D,C,Q],by linarith only [D,F,P]⟩⟩

theorem rationalBound_to_tail_height (l u : ℚ) (h : ℕ)
    (L : |l|≤((2^h:ℕ):ℚ)) (U : |u|≤((2^h:ℕ):ℚ)) :
    fitsHeight (h+1) (Fourier.ceilR l-1) ∧ fitsHeight (h+1) (u.floor+1) := by
  have D : (1:ℚ)≤((2^h:ℕ):ℚ) := by exact_mod_cast one_le_pow₀ (show 1≤(2:ℕ) by decide)
  have B : ((2^(h+1):ℕ):ℚ)=2*((2^h:ℕ):ℚ) := by rw [pow_succ];push_cast;ring
  obtain ⟨X,Y⟩ := roundedTail_abs l u _ D L U
  exact ⟨abs_cast_bound (B.symm ▸ X),abs_cast_bound (B.symm ▸ Y)⟩

#print axioms fullPlan_data_height
#print axioms rationalBound_to_tail_height
end BurningVerified.Symbolic.Refute.Transport
