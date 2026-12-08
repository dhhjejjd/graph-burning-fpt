import WideAdaptive

namespace BurningVerified.Named

def AdaptiveLower.Small (W : AdaptiveLower) : Prop := W=.tiny ∨ W=.pair

theorem adaptiveProbe_raw (A : RawInput) (H : 0<A.names.size) (k : ℕ) (K : k≤3) :
    match (adaptiveProbe A H k).1 with
    | .inl U => ∃ xs, U=.names xs
    | .inr W => W.Small := by
  unfold adaptiveProbe
  by_cases B : k≤2
  · simp only [if_pos B]
    cases E : A.solveTiny k with
    | none => exact Or.inl rfl
    | some xs => exact ⟨xs,rfl⟩
  · have E : k=3 := by omega
    subst k
    simp only [if_neg B,if_pos rfl]
    cases D : A.solveThree with
    | none => exact Or.inr rfl
    | some xs => exact ⟨xs,rfl⟩

theorem adaptiveBisect_raw_four (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (lower : AdaptiveLower) (B : hi≤4)
    (U : ∃ xs, upper=.names xs) (L : lower.Small) :
    let R := adaptiveBisect A H lo hi upper lower
    (∃ xs, R.upper=.names xs) ∧ R.lower.Small := by
  rw [adaptiveBisect]
  by_cases D : lo<hi
  · simp only [dif_pos D]
    let mid := lo+(hi-lo)/2
    have M : mid<hi := by dsimp [mid]; omega
    have D1 : mid-lo<hi-lo := by omega
    have D2 : hi-(mid+1)<hi-lo := by omega
    have P := adaptiveProbe_raw A H mid (by omega)
    cases E : (adaptiveProbe A H mid).1 with
    | inl v =>
      rw [E] at P
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact adaptiveBisect_raw_four A H lo mid v lower (by omega) P L
    | inr w =>
      rw [E] at P
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact adaptiveBisect_raw_four A H (mid+1) hi upper w B U P
  · rw [dif_neg D]
    exact ⟨U,L⟩
termination_by hi-lo

theorem wideStart_small_raw (A : RawInput) (B : burns A 4) :
    (∃ xs, (wideStart A).upper=.names xs) ∧ (wideStart A).lower.Small := by
  unfold wideStart
  by_cases H : 4<A.names.size
  · simp only [if_pos H]
    cases E : A.solveBounded 4 with
    | none => exact ((A.solveBounded_empty_iff 4).mp E B).elim
    | some xs => exact ⟨⟨xs,rfl⟩,Or.inl rfl⟩
  · simp only [if_neg H]
    exact ⟨⟨_,rfl⟩,Or.inl rfl⟩

theorem optimizeWide_small_raw (A : RawInput) (D : AdaptiveResult)
    (E : optimizeWide A=.ok D) (B : burns A 4) : D.certificate.lower.Small := by
  unfold optimizeWide at E
  by_cases H : 0<A.names.size
  · rw [dif_pos H] at E
    let t := wideStart A
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    obtain ⟨U,L⟩ := wideStart_small_raw A B
    have ⟨⟨xs,X⟩,P⟩ := adaptiveBisect_raw_four A H t.lo t.hi t.upper t.lower
      (wideStart_small A B) U L
    have X' : R.upper=.names xs := X
    have P' : R.lower.Small := P
    change (R.upper.reify A H R.rounds).map _ = .ok D at E
    rw [X'] at E
    obtain rfl := Except.ok.inj E
    exact P'
  · rw [dif_neg H] at E
    obtain rfl := Except.ok.inj E
    exact Or.inl rfl

theorem optimizeWide_small_probes (A : RawInput) (D : AdaptiveResult)
    (E : optimizeWide A=.ok D) (B : burns A 4) : D.probes≤4 := by
  obtain ⟨R,_,V,_,_,_,P,_⟩ := optimizeWide_certified A
  obtain rfl := Except.ok.inj (E.symm.trans V)
  have U := wideStart_small A B
  have N : (wideStart A).probes≤1 := by
    by_cases Z : 4<A.names.size
    · simp only [wideStart,if_pos Z]
      cases A.solveBounded 4 <;> exact le_rfl
    · simp [wideStart,Z]
  have C : Nat.clog 2 ((wideStart A).hi-(wideStart A).lo+1)≤3 :=
    Nat.clog_le_of_le_pow (by omega)
  omega

#print axioms adaptiveBisect_raw_four
#print axioms optimizeWide_small_raw
#print axioms optimizeWide_small_probes
end BurningVerified.Named
