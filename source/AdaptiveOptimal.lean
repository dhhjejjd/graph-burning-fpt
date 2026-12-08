import AdaptiveSearch

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine Symbolic.Refute

structure AdaptiveData where
  rounds : ℕ
  names : List String
  lower : AdaptiveLower

/-- The budget is read from the outer certificate only. A lower witness
    always applies at exactly rounds-1, never its own suggested budget. -/
def checkAdaptive (A : RawInput) (D : AdaptiveData) :
    Except String (CompactOptimalChecked A D.rounds) :=
  if D.rounds≤A.names.size then
    if U : (withBudget A D.rounds).checkNames D.names=true then
      if L : AdaptivePrior A D.rounds D.lower then
        .ok ⟨fun _ => D.names,U,by
          intro j J W
          have NJ : D.rounds≠0 := by omega
          obtain ⟨t,T,hs,P,Q⟩ := W
          exact D.lower.sound A (D.rounds-1) (L.resolve_left NJ) ⟨t,by omega,hs,P,Q⟩⟩
      else .error "adaptive lower certificate rejected"
    else .error "raw upper schedule rejected"
  else .error "certificate budget exceeds original vertex count"

theorem checkAdaptive_checked (A : RawInput) (D : AdaptiveData)
    (K : D.rounds≤A.names.size) (U : (withBudget A D.rounds).checkNames D.names=true)
    (L : AdaptivePrior A D.rounds D.lower) : ∃ W, checkAdaptive A D=.ok W := by
  unfold checkAdaptive
  rw [if_pos K,dif_pos U,dif_pos L]
  exact ⟨_,rfl⟩

structure AdaptiveResult where
  certificate : AdaptiveData
  probes : ℕ
  hardCalls : ℕ

def optimizeAdaptive (A : RawInput) : Except String AdaptiveResult :=
  if H : 0<A.names.size then
    let t := adaptiveStart A
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    (R.upper.reify A H R.rounds).map fun xs =>
      ⟨⟨R.rounds,xs,R.lower⟩,R.probes+t.probes,R.hardCalls⟩
  else .ok ⟨⟨0,[],.tiny⟩,0,0⟩

theorem optimizeAdaptive_certified (A : RawInput) :
    ∃ R W, optimizeAdaptive A=.ok R ∧ checkAdaptive A R.certificate=.ok W ∧
      R.certificate.rounds=A.burningNumber ∧ R.hardCalls≤R.probes ∧
      R.probes≤(adaptiveStart A).probes+
        Nat.clog 2 ((adaptiveStart A).hi-(adaptiveStart A).lo+1) ∧
      (burns A 3 → R.hardCalls=0) := by
  by_cases H : 0<A.names.size
  · let t := adaptiveStart A
    obtain ⟨Bt,Nh,Ut,Lt,_⟩ := adaptiveStart_valid A H
    let R := adaptiveBisect A H t.lo t.hi t.upper t.lower
    obtain ⟨_,Bh,U,L,C⟩ := adaptiveBisect_valid A H t.lo t.hi t.upper t.lower Bt Ut Lt
    have N : R.rounds≤A.names.size := Bh.trans Nh
    obtain ⟨xs,X,Y⟩ := AdaptiveUpper.reify_checked R.upper A H R.rounds N U
    let D : AdaptiveData := ⟨R.rounds,xs,R.lower⟩
    obtain ⟨W,E⟩ := checkAdaptive_checked A D N Y L
    have K : R.probes≤Nat.clog 2 (t.hi-t.lo+1) :=
      adaptiveBisect_probes_bound A H t.lo t.hi t.upper t.lower _
        (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
    refine ⟨⟨D,R.probes+t.probes,R.hardCalls⟩,W,?_,E,W.number,?_,?_,?_⟩
    · unfold optimizeAdaptive
      rw [dif_pos H]
      change (R.upper.reify A H R.rounds).map _=.ok _
      rw [X]
      rfl
    · change R.hardCalls≤R.probes+t.probes
      exact C.trans (Nat.le_add_right _ _)
    · change R.probes+t.probes≤t.probes+Nat.clog 2 (t.hi-t.lo+1)
      omega
    · intro B
      exact adaptiveBisect_small A H t.lo t.hi t.upper t.lower ((adaptiveStart_small A B).trans (by decide))
  · have N : A.names.size=0 := by omega
    have D0 : directIndices A=[] := by simp [directIndices,H]
    have P : (withBudget A 0).checkNames []=true := by
      simpa only [N,D0,List.map_nil] using direct_names_checked A
    let D : AdaptiveData := ⟨0,[],.tiny⟩
    obtain ⟨W,E⟩ := checkAdaptive_checked A D (Nat.zero_le _) P (Or.inl rfl)
    exact ⟨⟨D,0,0⟩,W,by simp [optimizeAdaptive,H,D],E,W.number,
      Nat.zero_le _,Nat.zero_le _,fun _ => rfl⟩

/-- No boxed-solver calls anywhere when the graph burns in at most three
    rounds, including initial upper-bound construction and positive reification. -/
theorem optimizeAdaptive_zero (A : RawInput) (R : AdaptiveResult)
    (E : optimizeAdaptive A=.ok R) (B : A.burningNumber≤3) : R.hardCalls=0 := by
  obtain ⟨S,_,V,_,_,_,_,Z⟩ := optimizeAdaptive_certified A
  have F : S=R := Except.ok.inj (V.symm.trans E)
  have M : burns A A.burningNumber :=
    Nat.sInf_mem (show {j : ℕ | burns A j}.Nonempty from ⟨A.names.size,burns_card A⟩)
  obtain ⟨t,T,h,L,P⟩ := M
  exact F ▸ Z ⟨t,T.trans B,h,L,P⟩

def writeAdaptiveLower : AdaptiveLower → Json
  | .tiny => .str "tiny"
  | .pair => .str "pair"
  | .four => .str "four"
  | .hybrid W => writeHybrid ⟨0,none,W⟩

def readAdaptiveLower : Json → Except String AdaptiveLower
  | .str "tiny" => .ok .tiny
  | .str "pair" => .ok .pair
  | .str "four" => .ok .four
  | J => (readHybrid J).map (fun D => .hybrid D.lower)

theorem readAdaptiveLower_write (L : AdaptiveLower) :
    readAdaptiveLower (writeAdaptiveLower L)=.ok L := by
  cases L with
  | tiny => rfl
  | pair => rfl
  | four => rfl
  | hybrid W =>
    have E : readHybrid (writeHybrid ⟨0,none,W⟩)=.ok ⟨0,none,W⟩ :=
      readHybrid_writeHybrid _ (by simp)
    have J : readAdaptiveLower (writeAdaptiveLower (.hybrid W)) =
      (readHybrid (writeHybrid ⟨0,none,W⟩)).map (fun D => .hybrid D.lower) := by
      cases W <;> rfl
    rw [J,E]
    rfl

def writeAdaptive (D : AdaptiveData) : Json :=
  Json.mkObj [("kind",toJson "optimal-adaptive-names"),("rounds",toJson D.rounds),
    ("names",namesJson D.names),("lower",writeAdaptiveLower D.lower)]

def readAdaptive (J : Json) : Except String AdaptiveData := do
  let kind ← (← J.getObjVal? "kind").getStr?
  if kind="optimal-adaptive-names" then
    pure ⟨← natKey J "rounds",← parseNames (← J.getObjVal? "names"),
      ← readAdaptiveLower (← J.getObjVal? "lower")⟩
  else throw "not an adaptive names certificate"

theorem readAdaptive_write (D : AdaptiveData) : readAdaptive (writeAdaptive D)=.ok D := by
  have K : (writeAdaptive D).getObjVal? "kind"=.ok (.str "optimal-adaptive-names") := rfl
  have R : natKey (writeAdaptive D) "rounds"=.ok D.rounds := rfl
  have N : (writeAdaptive D).getObjVal? "names"=.ok (namesJson D.names) := rfl
  have T : (writeAdaptive D).getObjVal? "lower"=.ok (writeAdaptiveLower D.lower) := rfl
  cases D
  simp only [readAdaptive,K,R,N,T,Json.getStr?,if_true,parseNames_namesJson,
    readAdaptiveLower_write,Bind.bind,Except.bind,Pure.pure,Except.pure]

def verify34 (A : RawInput) (J : Json) : Except String (Sigma (CompactOptimalChecked A)) :=
  match J.getObjVal? "kind" with
  | .ok (.str "optimal-adaptive-names") => do
    let D ← readAdaptive J
    let W ← checkAdaptive A D
    pure ⟨D.rounds,W⟩
  | _ => verify33 A J

theorem verify34_sound (A : RawInput) (J : Json) (W : Sigma (CompactOptimalChecked A))
    (_E : verify34 A J=.ok W) : W.1=A.burningNumber := W.2.number

def optimizeAdaptiveJson (A : RawInput) : Except String Json :=
  (optimizeAdaptive A).map fun R => writeAdaptive R.certificate

theorem optimizeAdaptiveJson_certified (A : RawInput) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeAdaptiveJson A=.ok J ∧ verify34 A J=.ok W ∧ W.1=A.burningNumber := by
  obtain ⟨R,W,E,V,N,_,_,_⟩ := optimizeAdaptive_certified A
  have K : (writeAdaptive R.certificate).getObjVal? "kind"=.ok (.str "optimal-adaptive-names") := rfl
  exact ⟨writeAdaptive R.certificate,⟨R.certificate.rounds,W⟩,
    by simp [optimizeAdaptiveJson,E,Except.map],
    by simp only [verify34,K,readAdaptive_write,V,Bind.bind,Except.bind,Pure.pure,Except.pure],N⟩

#print axioms optimizeAdaptive_certified
#print axioms optimizeAdaptive_zero
#print axioms readAdaptive_write
#print axioms optimizeAdaptiveJson_certified
end BurningVerified.Named
