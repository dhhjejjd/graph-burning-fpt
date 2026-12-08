import AdaptiveOptimal

namespace BurningVerified.Named

theorem adaptiveStart_high (A : RawInput) (B : 3<A.burningNumber) :
    (adaptiveStart A).lo=4 ∧ (adaptiveStart A).hi=A.names.size := by
  have N : A.burningNumber≤A.names.size :=
    Nat.sInf_le (show burns A A.names.size from burns_card A)
  have H : 3<A.names.size := B.trans_le N
  have Z : ¬burns A 3 := fun F => (not_le_of_gt B) (Nat.sInf_le F)
  simp [adaptiveStart,H,A.solveThree_empty_iff.mpr Z]

theorem optimizeAdaptive_hard_budget (A : RawInput) (R : AdaptiveResult)
    (E : optimizeAdaptive A=.ok R) :
    R.hardCalls≤Nat.clog 2 ((adaptiveStart A).hi-(adaptiveStart A).lo+1) := by
  unfold optimizeAdaptive at E
  by_cases H : 0<A.names.size
  · rw [dif_pos H] at E
    let t := adaptiveStart A
    let S := adaptiveBisect A H t.lo t.hi t.upper t.lower
    change (S.upper.reify A H S.rounds).map _=.ok R at E
    cases V : S.upper.reify A H S.rounds with
    | error msg => simp [V,Except.map] at E
    | ok xs =>
      rw [V] at E
      obtain rfl := Except.ok.inj E
      obtain ⟨B,_,U,L,_⟩ := adaptiveStart_valid A H
      have K := (adaptiveBisect_valid A H t.lo t.hi t.upper t.lower B U L).2.2.2.2
      exact K.trans (adaptiveBisect_probes_bound A H t.lo t.hi t.upper t.lower _
        (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)))
  · rw [dif_neg H] at E
    obtain rfl := Except.ok.inj E
    exact Nat.zero_le _

theorem optimizeAdaptive_high_bound (A : RawInput) (R : AdaptiveResult)
    (E : optimizeAdaptive A=.ok R) (B : 3<A.burningNumber) :
    R.hardCalls≤Nat.clog 2 (A.names.size-3) := by
  have ⟨L,U⟩ := adaptiveStart_high A B
  have K := optimizeAdaptive_hard_budget A R E
  rw [L,U] at K
  have F : A.burningNumber≤A.names.size :=
    Nat.sInf_le (show burns A A.names.size from burns_card A)
  rwa [show A.names.size-4+1=A.names.size-3 by omega] at K

theorem optimizeAdaptive_small_probes (A : RawInput) (R : AdaptiveResult)
    (E : optimizeAdaptive A=.ok R) (B : A.burningNumber≤3) :
    R.probes≤3 := by
  obtain ⟨S,_,V,_,_,_,Bound,_⟩ := optimizeAdaptive_certified A
  obtain rfl := Except.ok.inj (E.symm.trans V)
  have M : burns A A.burningNumber :=
    Nat.sInf_mem (show {j : ℕ | burns A j}.Nonempty from ⟨A.names.size,burns_card A⟩)
  obtain ⟨t,T,h,L,P⟩ := M
  have H := adaptiveStart_small A ⟨t,T.trans B,h,L,P⟩
  have I : (adaptiveStart A).probes≤1 := by
    by_cases Q : 3<A.names.size
    · simp only [adaptiveStart,if_pos Q]
      cases A.solveThree <;> exact le_rfl
    · simp [adaptiveStart,Q]
  have J : Nat.clog 2 ((adaptiveStart A).hi-(adaptiveStart A).lo+1)≤2 :=
    Nat.clog_le_of_le_pow (by omega)
  omega

theorem adaptiveStart_small_raw (A : RawInput) (B : burns A 3) :
    (∃ xs, (adaptiveStart A).upper=.names xs) ∧ (adaptiveStart A).lower=.tiny := by
  unfold adaptiveStart
  by_cases H : 3<A.names.size
  · simp only [if_pos H]
    cases E : A.solveThree with
    | none => exact ((A.solveThree_empty_iff.mp E) B).elim
    | some xs => exact ⟨⟨xs,rfl⟩,rfl⟩
  · simp only [if_neg H]
    exact ⟨⟨_,rfl⟩,by trivial⟩

theorem adaptiveBisect_small_raw (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : AdaptiveUpper) (B : hi≤3)
    (U : ∃ xs, upper=.names xs) :
    let R := adaptiveBisect A H lo hi upper .tiny
    (∃ xs, R.upper=.names xs) ∧ R.lower=.tiny := by
  rw [adaptiveBisect]
  by_cases D : lo<hi
  · simp only [dif_pos D]
    let mid := lo+(hi-lo)/2
    have V : mid<hi := by dsimp [mid]; omega
    have D1 : mid-lo<hi-lo := by omega
    have D2 : hi-(mid+1)<hi-lo := by omega
    have W : mid≤2 := by omega
    simp only [show lo+(hi-lo)/2=mid from rfl,adaptiveProbe,if_pos W]
    cases E : A.solveTiny mid with
    | none =>
      exact adaptiveBisect_small_raw A H (mid+1) hi upper B U
    | some ns =>
      exact adaptiveBisect_small_raw A H lo mid (.names ns) (V.le.trans B) ⟨ns,rfl⟩
  · rw [dif_neg D]
    exact ⟨U,rfl⟩
termination_by hi-lo

/-- In the low-optimum branch, the final lower witness is a raw tiny check,
    and the final positive names were obtained without model reification. -/
theorem optimizeAdaptive_small_raw (A : RawInput) (D : AdaptiveResult)
    (E : optimizeAdaptive A=.ok D) (B : burns A 3) :
    D.certificate.lower=.tiny := by
  unfold optimizeAdaptive at E
  by_cases H : 0<A.names.size
  · rw [dif_pos H] at E
    let t := adaptiveStart A
    obtain ⟨U,L⟩ := adaptiveStart_small_raw A B
    have L' : t.lower=.tiny := L
    let R := adaptiveBisect A H t.lo t.hi t.upper .tiny
    have ⟨⟨xs,X⟩,P⟩ := adaptiveBisect_small_raw A H t.lo t.hi t.upper
      (adaptiveStart_small A B) U
    have X' : R.upper=.names xs := X
    have P' : R.lower=.tiny := P
    change ((adaptiveBisect A H t.lo t.hi t.upper t.lower).upper.reify _ _ _).map _=.ok D at E
    rw [L'] at E
    change (R.upper.reify A H R.rounds).map _=.ok D at E
    rw [X'] at E
    obtain rfl := Except.ok.inj E
    exact P'
  · rw [dif_neg H] at E
    obtain rfl := Except.ok.inj E
    rfl

#print axioms optimizeAdaptive_high_bound
#print axioms optimizeAdaptive_small_probes
#print axioms adaptiveBisect_small_raw
#print axioms optimizeAdaptive_small_raw
end BurningVerified.Named
