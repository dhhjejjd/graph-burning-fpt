import HybridWire

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine Symbolic.Refute

theorem accepted_burns (A : RawInput) (H : 0<A.names.size) (k : ℕ) (M : ModelCert)
    (V : AcceptedAt A H k M) : burns A k :=
  ((withBudget A k).compress_complete H).mp ⟨M,V⟩

/-- An intact upper model or a verified lower witness. The second field counts
    actual calls to the old complete decision routine, including positive calls. -/
def hybridProbe (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    (ModelCert ⊕ LowerWitness) × ℕ :=
  match A.chooseVolume k with
  | some T => (.inr (.volume T),0)
  | none => ((solveNamed (withBudget A k) H).map id LowerWitness.boxed,1)

theorem hybridProbe_valid (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    match (hybridProbe A H k).1 with
    | .inl M => AcceptedAt A H k M
    | .inr W => W.check A k=true := by
  unfold hybridProbe
  cases E : A.chooseVolume k with
  | some T =>
    change (LowerWitness.volume T).check A k=true
    obtain ⟨S,R,V⟩ := A.chooseVolume_sound k T E
    simpa [LowerWitness.check,R] using V
  | none =>
    have V := solveNamed_valid (withBudget A k) H
    cases D : solveNamed (withBudget A k) H with
    | inl M =>
      rw [D] at V
      exact V
    | inr ps =>
      rw [D] at V
      change checkNoBurnBox (withBudget A k) k ps=true at V
      rw [checkNoBurnBox_reset] at V
      exact V

theorem hybridProbe_cost (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    (hybridProbe A H k).2 ≤ 1 := by
  unfold hybridProbe
  split <;> simp

/-- The new oracle may replace a negative proof, but cannot change the sign. -/
theorem hybridProbe_sign (A : RawInput) (H : 0<A.names.size) (k : ℕ) :
    (hybridProbe A H k).1.isLeft = (solveNamed (withBudget A k) H).isLeft := by
  unfold hybridProbe
  cases E : A.chooseVolume k with
  | none => cases solveNamed (withBudget A k) H <;> rfl
  | some T =>
    have V := solveNamed_valid (withBudget A k) H
    cases D : solveNamed (withBudget A k) H with
    | inr ps => rfl
    | inl M =>
      rw [D] at V
      obtain ⟨S,R,W⟩ := A.chooseVolume_sound k T E
      exact (A.volumeBlocks_sound k S W (accepted_burns A H k M V)).elim

structure HybridSearch where
  rounds : ℕ
  model : ModelCert
  lower : LowerWitness
  probes : ℕ
  hardCalls : ℕ

def HybridPrior (A : RawInput) (lo : ℕ) (L : LowerWitness) : Prop :=
  lo=0 ∨ L.check A (lo-1)=true

def hybridBisect (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : LowerWitness) : HybridSearch :=
  if D : lo<hi then
    let mid := lo+(hi-lo)/2
    let P := hybridProbe A H mid
    let R := match P.1 with
      | .inl M => hybridBisect A H lo mid M lower
      | .inr N => hybridBisect A H (mid+1) hi upper N
    {R with probes := R.probes+1, hardCalls := R.hardCalls+P.2}
  else ⟨hi,upper,lower,0,0⟩
termination_by hi-lo
decreasing_by all_goals omega

theorem hybridBisect_valid (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : LowerWitness) (B : lo≤hi)
    (U : AcceptedAt A H hi upper) (L : HybridPrior A lo lower) :
    let c := hybridBisect A H lo hi upper lower
    lo≤c.rounds ∧ c.rounds≤hi ∧ AcceptedAt A H c.rounds c.model ∧
    HybridPrior A c.rounds c.lower ∧ c.hardCalls≤c.probes := by
  rw [hybridBisect]
  by_cases D : lo<hi
  · simp only [if_pos D,dif_pos D]
    let mid := lo+(hi-lo)/2
    have W : lo≤mid := by dsimp [mid]; omega
    have V : mid<hi := by dsimp [mid]; omega
    have W1 : mid-lo<hi-lo := by omega
    have W2 : hi-(mid+1)<hi-lo := by omega
    have Z := hybridProbe_valid A H mid
    have Cost := hybridProbe_cost A H mid
    cases E : (hybridProbe A H mid).1 with
    | inl M =>
      rw [E] at Z
      obtain ⟨A1,A2,A3,A4,A5⟩ := hybridBisect_valid A H lo mid M lower W Z L
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact ⟨A1,A2.trans V.le,A3,A4,by omega⟩
    | inr ps =>
      rw [E] at Z
      have K : HybridPrior A (mid+1) ps := Or.inr (by simpa using Z)
      obtain ⟨A1,A2,A3,A4,A5⟩ := hybridBisect_valid A H (mid+1) hi upper ps (by omega) U K
      simp only [show lo+(hi-lo)/2=mid from rfl,E]
      exact ⟨by omega,A2,A3,A4,by omega⟩
  · have X : lo=hi := by omega
    subst lo
    simp [U,L]
termination_by hi-lo

theorem hybridBisect_probes_bound (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : LowerWitness) (b : ℕ) (B : hi-lo<2^b) :
    (hybridBisect A H lo hi upper lower).probes≤b := by
  induction b generalizing lo hi upper lower with
  | zero =>
    have E : ¬lo<hi := by simp at B; omega
    rw [hybridBisect,dif_neg E]
  | succ b ih =>
    rw [hybridBisect]
    by_cases D : lo<hi
    · simp only [dif_pos D]
      let mid := lo+(hi-lo)/2
      have U : mid-lo<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      have L : hi-(mid+1)<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      cases E : (hybridProbe A H mid).1 with
      | inl M =>
        simp only [show lo+(hi-lo)/2=mid from rfl,E]
        exact Nat.add_le_add_right (ih lo mid M lower U) 1
      | inr N =>
        simp only [show lo+(hi-lo)/2=mid from rfl,E]
        exact Nat.add_le_add_right (ih (mid+1) hi upper N L) 1
    · rw [dif_neg D]
      exact Nat.zero_le _

theorem hybridBisect_log_bound (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : LowerWitness) :
    (hybridBisect A H lo hi upper lower).probes≤Nat.clog 2 (hi-lo+1) :=
  hybridBisect_probes_bound A H lo hi upper lower _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))

/-- Compare with the exact old bisection, even if the initial evidence
    differs. Only branch decisions on the budget affect the interval. -/
theorem hybridBisect_matches (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (u v : ModelCert) (l : LowerWitness) (p : List Proof) :
    (hybridBisect A H lo hi u l).rounds=(bisect A H lo hi v p).1.rounds ∧
    (hybridBisect A H lo hi u l).probes=(bisect A H lo hi v p).2 := by
  rw [hybridBisect,bisect]
  by_cases B : lo<hi
  · simp only [dif_pos B,if_pos B]
    let mid := lo+(hi-lo)/2
    have WL : mid-lo<hi-lo := by dsimp [mid]; omega
    have WR : hi-(mid+1)<hi-lo := by dsimp [mid]; omega
    have Z := hybridProbe_sign A H mid
    cases E : (hybridProbe A H mid).1 with
    | inl M =>
      cases D : solveNamed (withBudget A mid) H with
      | inl N =>
        have P := hybridBisect_matches A H lo mid M N l p
        simp only [show lo+(hi-lo)/2=mid from rfl,E,D]
        exact ⟨P.1,congrArg (·+1) P.2⟩
      | inr P => simp [E,D,Sum.isLeft] at Z
    | inr N =>
      cases D : solveNamed (withBudget A mid) H with
      | inl M => simp [E,D,Sum.isLeft] at Z
      | inr Q =>
        have P := hybridBisect_matches A H (mid+1) hi u v N Q
        simp only [show lo+(hi-lo)/2=mid from rfl,E,D]
        exact ⟨P.1,congrArg (·+1) P.2⟩
  · simp [B]
termination_by hi-lo

theorem hybridBisect_saves_root (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (u : ModelCert) (l : LowerWitness) (U : AcceptedAt A H hi u)
    (B : lo<hi) (T : VolumeTarget) (P : A.chooseVolume (lo+(hi-lo)/2)=some T) :
    (hybridBisect A H lo hi u l).hardCalls<(hybridBisect A H lo hi u l).probes := by
  let mid := lo+(hi-lo)/2
  have P0 : A.chooseVolume mid=some T := P
  have Z : hybridProbe A H mid=(.inr (.volume T),0) := by simp [hybridProbe,P0]
  have V := hybridProbe_valid A H mid
  rw [Z] at V
  have PR : HybridPrior A (mid+1) (.volume T) := Or.inr (by simpa using V)
  have BB : mid+1≤hi := by dsimp [mid]; omega
  have Cost := (hybridBisect_valid A H (mid+1) hi u (.volume T) BB U PR).2.2.2.2
  rw [hybridBisect]
  simp only [dif_pos B,show lo+(hi-lo)/2=mid from rfl,Z,Nat.add_zero]
  omega

#print axioms hybridBisect_matches
#print axioms hybridBisect_saves_root

def candidateHybrid (A : RawInput) (H : 0<A.names.size) (c : HybridSearch) : Except String HybridData :=
  let C := (withBudget A c.rounds).compress H
  (prepareRunModel C.compact c.model).map fun Q => ⟨c.rounds,some (writeRunDoc Q),c.lower⟩

theorem candidateHybrid_checked (A : RawInput) (H : 0<A.names.size) (c : HybridSearch)
    (K : c.rounds≤A.names.size) (P : HybridPrior A c.rounds c.lower)
    (M : AcceptedAt A H c.rounds c.model) :
    ∃ D W, candidateHybrid A H c=.ok D ∧ checkHybridOptimal A D=.ok W ∧
      D.rounds=c.rounds ∧ D.positive≠some Json.null := by
  let C := (withBudget A c.rounds).compress H
  obtain ⟨Q,E⟩ := (prepareRunModel_exact C.compact c.model).mpr
    ((decoded_model_iff C.compact c.model).mpr M)
  have J : 0<c.rounds := by
    obtain ⟨t,T,ss,Leg,B⟩ := accepted_burns A H c.rounds c.model M
    by_contra! L
    have TT : t=0 := by omega
    subst t
    have Zero : ss=[] := List.length_eq_zero_iff.mp (legal_length Leg)
    have X := B ⟨0,H⟩
    simp [Zero,Burned] at X
  have Low : c.lower.check A (c.rounds-1)=true := P.resolve_left (Nat.ne_of_gt J)
  let D : HybridData := ⟨c.rounds,some (writeRunDoc Q),c.lower⟩
  have R : verifyRunDoc C.compact (writeRunDoc Q)=.ok Q :=
    prepared_wire_replays C.compact c.model Q E
  have Cert : ∃ W, checkHybridOptimal A D=.ok W := by
    have HK : 0<c.rounds ∧ c.rounds≤A.names.size := ⟨J,K⟩
    cases F : c.lower with
    | boxed ps =>
      rw [F] at Low
      change checkNoBurnBox A (c.rounds-1) ps=true at Low
      simp only [D,checkHybridOptimal,F,checkCompactOptimal,dif_pos H,dif_pos HK,
        fromOpt,Bind.bind,Except.bind,dif_pos Low,Pure.pure,Except.pure]
      rw [show verifyRunDoc ((withBudget A c.rounds).compress H).compact (writeRunDoc Q)=.ok Q from R]
      exact ⟨_,rfl⟩
    | volume T =>
      rw [F] at Low
      simp only [D,checkHybridOptimal,F,checkCompactLower,dif_pos H,dif_pos HK,
        fromOpt,Bind.bind,Except.bind,dif_pos Low,Pure.pure,Except.pure]
      rw [show verifyRunDoc ((withBudget A c.rounds).compress H).compact (writeRunDoc Q)=.ok Q from R]
      exact ⟨_,rfl⟩
    | weighted ws =>
      rw [F] at Low
      simp only [D,checkHybridOptimal,F,checkCompactLower,dif_pos H,dif_pos HK,
        fromOpt,Bind.bind,Except.bind,dif_pos Low,Pure.pure,Except.pure]
      rw [show verifyRunDoc ((withBudget A c.rounds).compress H).compact (writeRunDoc Q)=.ok Q from R]
      exact ⟨_,rfl⟩
  obtain ⟨W,V⟩ := Cert
  refine ⟨D,W,?_,V,rfl,?_⟩
  · change (prepareRunModel C.compact c.model).map _=.ok D
    rw [E]
    rfl
  · intro X
    have Y := Option.some.inj X
    change Json.obj _=Json.null at Y
    contradiction

structure HybridOptimization where
  certificate : HybridData
  probes : ℕ
  hardCalls : ℕ

/-- Counts include the initial complete solver call on nonempty graphs. -/
def optimizeHybrid (A : RawInput) : Except String HybridOptimization :=
  if H : 0<A.names.size then
    match solveNamed (withBudget A A.names.size) H with
    | .inl M =>
      let C := hybridBisect A H 0 A.names.size M (.boxed [])
      (candidateHybrid A H C).map fun D => ⟨D,C.probes,C.hardCalls+1⟩
    | .inr _ => .error "known feasible upper bound refused"
  else .ok ⟨⟨0,none,.boxed []⟩,0,0⟩

theorem optimizeHybrid_certified (A : RawInput) :
    ∃ D W, optimizeHybrid A=.ok D ∧ checkHybridOptimal A D.certificate=.ok W ∧
      D.certificate.rounds=A.burningNumber ∧
      D.certificate.positive≠some Json.null ∧
      D.hardCalls≤D.probes+1 ∧ D.probes≤Nat.clog 2 (A.names.size+1) := by
  by_cases H : 0<A.names.size
  · have S := solveNamed_valid (withBudget A A.names.size) H
    cases E : solveNamed (withBudget A A.names.size) H with
    | inr ps =>
      rw [E] at S
      change checkNoBurnBox (withBudget A A.names.size) A.names.size ps=true at S
      rw [checkNoBurnBox_reset] at S
      exact False.elim (checkNoBurnBox_sound A _ _ S (burns_card A))
    | inl M =>
      rw [E] at S
      have U : AcceptedAt A H A.names.size M := S
      obtain ⟨_,B,V,L,Cost⟩ := hybridBisect_valid A H 0 A.names.size M (.boxed []) (Nat.zero_le _) U (Or.inl rfl)
      obtain ⟨D,W,R,T,_,J⟩ := candidateHybrid_checked A H _ B L V
      let C := hybridBisect A H 0 A.names.size M (.boxed [])
      exact ⟨⟨D,C.probes,C.hardCalls+1⟩,W,by simp [optimizeHybrid,H,E,R,C,Except.map],T,W.number,J,
        Nat.add_le_add_right Cost 1,by simpa [C] using hybridBisect_log_bound A H 0 A.names.size M (.boxed [])⟩
  · let D : HybridData := ⟨0,none,.boxed []⟩
    have V : ∃ W, checkHybridOptimal A D=.ok W := by
      simp [checkHybridOptimal,checkCompactOptimal,H,D]
    obtain ⟨W,E⟩ := V
    exact ⟨⟨D,0,0⟩,W,by simp [optimizeHybrid,H,D],E,W.number,by simp [D],by simp,by simp⟩

def optimizeHybridJson (A : RawInput) : Except String Json :=
  (optimizeHybrid A).map fun D => writeHybrid D.certificate

theorem optimizeHybridJson_certified (A : RawInput) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeHybridJson A=.ok J ∧ verifyHybrid A J=.ok W ∧ W.1=A.burningNumber := by
  obtain ⟨D,W,E,V,K,N,_,_⟩ := optimizeHybrid_certified A
  exact ⟨writeHybrid D.certificate,⟨D.certificate.rounds,W⟩,by simp [optimizeHybridJson,E,Except.map],
    verifyHybrid_write A D.certificate W N V,K⟩

#print axioms hybridProbe_valid
#print axioms hybridProbe_sign
#print axioms hybridBisect_valid
#print axioms hybridBisect_log_bound
#print axioms optimizeHybridJson_certified
end BurningVerified.Named
