import AdaptiveCosts
import BoundedCover

namespace BurningVerified.Named
open Lean

/-- Opt-in wider probe, to avoid routinely incurring the larger pure
    enumeration on arbitrary high-burning-number graphs. -/
def wideStart (A : RawInput) : AdaptiveStart :=
  let init := AdaptiveUpper.names ((directIndices A).map (fun i => A.names[i]))
  if 4<A.names.size then
    match A.solveBounded 4 with
    | some xs => ⟨0,4,.names xs,.tiny,1⟩
    | none => ⟨5,A.names.size,init,.four,1⟩
  else ⟨0,A.names.size,init,.tiny,0⟩

theorem wideStart_valid (A : RawInput) (H : 0<A.names.size) :
    let t := wideStart A
    t.lo≤t.hi ∧ t.hi≤A.names.size ∧ t.upper.Valid A H t.hi ∧
    AdaptivePrior A t.lo t.lower ∧ t.probes≤1 := by
  unfold wideStart
  by_cases Z : 4<A.names.size
  · simp only [if_pos Z]
    cases E : A.solveBounded 4 with
    | none => exact ⟨Nat.succ_le_of_lt Z,le_rfl,direct_names_checked A,
        Or.inr (by simp [AdaptiveLower.check,E]),le_rfl⟩
    | some xs => exact ⟨Nat.zero_le _,Z.le,A.solveBounded_checked 4 xs E,Or.inl rfl,le_rfl⟩
  · simp only [if_neg Z]
    exact ⟨Nat.zero_le _,le_rfl,direct_names_checked A,Or.inl rfl,by decide⟩

theorem wideStart_small (A : RawInput) (B : burns A 4) : (wideStart A).hi≤4 := by
  unfold wideStart
  by_cases Z : 4<A.names.size
  · simp only [if_pos Z]
    cases E : A.solveBounded 4 with
    | none => exact ((A.solveBounded_empty_iff 4).mp E B).elim
    | some xs => exact le_rfl
  · simpa [Z] using Nat.le_of_not_gt Z

def optimizeWide (A : RawInput) : Except String AdaptiveResult :=
  if H : 0<A.names.size then
    let t := wideStart A
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    (R.upper.reify A H R.rounds).map fun xs =>
      ⟨⟨R.rounds,xs,R.lower⟩,R.probes+t.probes,R.hardCalls⟩
  else .ok ⟨⟨0,[],.tiny⟩,0,0⟩

theorem optimizeWide_certified (A : RawInput) :
    ∃ R W, optimizeWide A=.ok R ∧ checkAdaptive A R.certificate=.ok W ∧
      R.certificate.rounds=A.burningNumber ∧
      R.hardCalls≤Nat.clog 2 ((wideStart A).hi-(wideStart A).lo+1) ∧
      R.probes≤(wideStart A).probes+Nat.clog 2 ((wideStart A).hi-(wideStart A).lo+1) ∧
      (burns A 4 → R.hardCalls=0) := by
  by_cases H : 0<A.names.size
  · let t := wideStart A
    obtain ⟨Bt,Nh,Ut,Lt,_⟩ := wideStart_valid A H
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    obtain ⟨_,Bh,U,L,C⟩ := adaptiveBisect_valid A H t.lo t.hi t.upper t.lower Bt Ut Lt
    have N : R.rounds≤A.names.size := Bh.trans Nh
    obtain ⟨xs,X,Y⟩ := AdaptiveUpper.reify_checked R.upper A H R.rounds N U
    let D : AdaptiveData := ⟨R.rounds,xs,R.lower⟩
    obtain ⟨W,E⟩ := checkAdaptive_checked A D N Y L
    have K : R.probes≤Nat.clog 2 (t.hi-t.lo+1) :=
      adaptiveBisect_probes_bound A H t.lo t.hi t.upper t.lower _
        (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
    refine ⟨⟨D,R.probes+t.probes,R.hardCalls⟩,W,?_,E,W.number,C.trans K,?_,?_⟩
    · unfold optimizeWide
      rw [dif_pos H]
      change (R.upper.reify A H R.rounds).map _=.ok _
      rw [X]
      rfl
    · change R.probes+t.probes≤t.probes+Nat.clog 2 (t.hi-t.lo+1)
      omega
    · intro B
      exact adaptiveBisect_small A H t.lo t.hi t.upper t.lower (wideStart_small A B)
  · have N : A.names.size=0 := by omega
    have D0 : directIndices A=[] := by simp [directIndices,H]
    have P : (withBudget A 0).checkNames []=true := by
      simpa only [N,D0,List.map_nil] using direct_names_checked A
    let D : AdaptiveData := ⟨0,[],.tiny⟩
    obtain ⟨W,E⟩ := checkAdaptive_checked A D (Nat.zero_le _) P (Or.inl rfl)
    exact ⟨⟨D,0,0⟩,W,by simp [optimizeWide,H,D],E,W.number,
      Nat.zero_le _,Nat.zero_le _,fun _ => rfl⟩

theorem optimizeWide_zero (A : RawInput) (R : AdaptiveResult)
    (E : optimizeWide A=.ok R) (B : A.burningNumber≤4) : R.hardCalls=0 := by
  obtain ⟨S,_,V,_,_,_,_,Z⟩ := optimizeWide_certified A
  have F : S=R := Except.ok.inj (V.symm.trans E)
  have M : burns A A.burningNumber :=
    Nat.sInf_mem (show {j : ℕ | burns A j}.Nonempty from ⟨A.names.size,burns_card A⟩)
  obtain ⟨t,T,h,L,P⟩ := M
  exact F ▸ Z ⟨t,T.trans B,h,L,P⟩

theorem optimizeWide_high_bound (A : RawInput) (R : AdaptiveResult)
    (E : optimizeWide A=.ok R) (B : 4<A.burningNumber) :
    R.hardCalls≤Nat.clog 2 (A.names.size-4) := by
  obtain ⟨S,_,V,_,_,K,_,_⟩ := optimizeWide_certified A
  obtain rfl := Except.ok.inj (E.symm.trans V)
  have N : A.burningNumber≤A.names.size := Nat.sInf_le
    (show burns A A.names.size from burns_card A)
  have H : 4<A.names.size := B.trans_le N
  have Z : ¬burns A 4 := fun F => (not_le_of_gt B) (Nat.sInf_le F)
  have T : (wideStart A).hi-(wideStart A).lo+1=A.names.size-4 := by
    simp [wideStart,H,(A.solveBounded_empty_iff 4).mpr Z]
    omega
  rwa [T] at K

def optimizeWideJson (A : RawInput) : Except String Json :=
  (optimizeWide A).map fun R => writeAdaptive R.certificate

theorem optimizeWideJson_certified (A : RawInput) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeWideJson A=.ok J ∧ verify34 A J=.ok W ∧ W.1=A.burningNumber := by
  obtain ⟨R,W,E,V,N,_,_,_⟩ := optimizeWide_certified A
  have K : (writeAdaptive R.certificate).getObjVal? "kind"=.ok (.str "optimal-adaptive-names") := rfl
  exact ⟨writeAdaptive R.certificate,⟨R.certificate.rounds,W⟩,
    by simp [optimizeWideJson,E,Except.map],
    by simp only [verify34,K,readAdaptive_write,V,Bind.bind,Except.bind,Pure.pure,Except.pure],N⟩

#print axioms optimizeWide_zero
#print axioms optimizeWide_high_bound
#print axioms optimizeWideJson_certified
end BurningVerified.Named
