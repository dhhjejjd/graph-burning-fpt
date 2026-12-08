import NamedRunPlan
import RefuteOptimalNumber

namespace BurningVerified.Named
open Lean ReplayJson HistoryIO HistoryEngine Corridors Symbolic.Refute

structure CompactOptimalData where
  rounds : ℕ
  positive : Option Json
  lower : List Proof

/-- Holding a result does not compute its potentially long history.  The proof
    fields are erased at runtime; the names thunk is forced only on request. -/
structure CompactOptimalChecked (A : RawInput) (k : ℕ) where
  names : Unit → List String
  legal : (withBudget A k).checkNames (names ())=true
  lower : ∀ j<k, ¬burns A j

def checkCompactOptimal (A : RawInput) (D : CompactOptimalData) :
    Except String (CompactOptimalChecked A D.rounds) :=
  if H : 0<A.names.size then do
    if K : 0<D.rounds ∧ D.rounds≤A.names.size then
      let B := withBudget A D.rounds
      let C := B.compress H
      let J ← fromOpt "missing compressed positive certificate" D.positive
      let Q ← verifyRunDoc C.compact J
      if L : checkNoBurnBox A (D.rounds-1) D.lower=true then
        pure ⟨fun _ => C.runNames Q,C.runNames_valid Q,by
          intro j J W
          obtain ⟨t,T,hs,U,V⟩ := W
          exact checkNoBurnBox_sound A (D.rounds-1) D.lower L
            ⟨t,by omega,hs,U,V⟩⟩
      else throw "lower-bound proof rejected"
    else throw "invalid claimed optimum for a nonempty graph"
  else
    if K : D.rounds=0 ∧ D.positive.isNone=true ∧ D.lower.isEmpty=true then
      .ok ⟨fun _ => [],by
        apply checkEmpty_sound
        have N : A.names.size=0 := by omega
        simp [checkEmpty,withBudget,Array.isEmpty,N],
        by intro j J; omega⟩
    else .error "empty optimum requires zero rounds and no certificates"

theorem CompactOptimalChecked.history {A : RawInput} {k : ℕ}
    (W : CompactOptimalChecked A k) :
    ∃ ss, A.readNames (W.names ())=.ok ss ∧ ss.length=k ∧
      Legal A.edge k (stamp 0 [] ss) ∧ ∀ v, Burned A.edge k (stamp 0 [] ss) v := by
  obtain ⟨ss,R,T,L,C⟩ := ((withBudget A k).checkNames_exact _).mp W.legal
  change A.readNames (W.names ())=.ok ss at R
  change ss.length≤k at T
  have U : ss.length=k := by
    by_contra N
    have D : ss.length<k := by omega
    exact W.lower ss.length D ⟨_,le_refl _,_,L,C⟩
  exact ⟨ss,R,U,U ▸ L,fun v => U ▸ C v⟩

theorem CompactOptimalChecked.number {A : RawInput} {k : ℕ}
    (W : CompactOptimalChecked A k) : k=A.burningNumber := by
  obtain ⟨ss,_,T,L,C⟩ := W.history
  subst k
  exact burningNumber_at A ss L C W.lower

theorem CompactOptimalChecked.standard {A : RawInput} {k : ℕ}
    (W : CompactOptimalChecked A k) (H : 0<A.names.size) :
    k=sInf {j | StandardCover A.simpleGraph j} :=
  W.number.trans (burningNumber_standard A H)

theorem RawInput.readNames_length (A : RawInput) (ns : List String)
    (ids : List (Fin A.names.size)) (E : A.readNames ns=.ok ids) :
    ids.length=ns.length := by
  induction ns generalizing ids with
  | nil =>
    have X : ids=[] := (Except.ok.inj E).symm
    simp [X]
  | cons n ns ih =>
    unfold RawInput.readNames at E
    rw [List.mapM_cons] at E
    cases F : lookupName A.names n with
    | none => simp [F,fromOpt,Bind.bind,Except.bind] at E
    | some i =>
      change (fromOpt _ (lookupName A.names n)).bind _=.ok ids at E
      rw [F] at E
      change (A.readNames ns).bind (fun ts => Except.ok (i::ts))=.ok ids at E
      cases N : A.readNames ns with
      | error s => simp [N,Except.bind] at E
      | ok ts =>
        rw [N] at E
        obtain rfl := Except.ok.inj E
        simp [ih ts N]

theorem CompactOptimalChecked.printed {A : RawInput} {k : ℕ}
    (W : CompactOptimalChecked A k) : (W.names ()).length=A.burningNumber := by
  obtain ⟨ss,R,T,_,_⟩ := W.history
  have N : (W.names ()).length=ss.length := (A.readNames_length _ _ R).symm
  exact N.trans (T.trans W.number)

def candidateCompact (A : RawInput) (H : 0<A.names.size) (c : Candidate) :
    Except String CompactOptimalData :=
  let C := (withBudget A c.rounds).compress H
  (prepareRunModel C.compact c.model).map
    fun Q => ⟨c.rounds,some (writeRunDoc Q),c.lower⟩

theorem candidateCompact_checked (A : RawInput) (H : 0<A.names.size) (c : Candidate)
    (K : c.rounds≤A.names.size) (P : Prior A c.rounds c.lower)
    (M : ((withBudget A c.rounds).compress H).compact.accept c.model=true) :
    ∃ D W, candidateCompact A H c=.ok D ∧ checkCompactOptimal A D=.ok W ∧ D.rounds=c.rounds := by
  let C := (withBudget A c.rounds).compress H
  obtain ⟨Q,E⟩ := (prepareRunModel_exact C.compact c.model).mpr
    ((decoded_model_iff C.compact c.model).mpr M)
  have J : 0<c.rounds := by
    have V := C.runPlan_burns Q
    obtain ⟨t,T,ss,Leg,B⟩ := V
    by_contra! L
    have TT : t=0 := by change t≤c.rounds at T; omega
    subst t
    have Zero : ss=[] := List.length_eq_zero_iff.mp (legal_length Leg)
    have X := B ⟨0,H⟩
    simp [Zero,Burned] at X
  have Low : checkNoBurnBox A (c.rounds-1) c.lower=true := P.resolve_left (Nat.ne_of_gt J)
  let D : CompactOptimalData := ⟨c.rounds,some (writeRunDoc Q),c.lower⟩
  have Cert : ∃ W, checkCompactOptimal A D=.ok W := by
    unfold checkCompactOptimal
    simp only [dif_pos H,D,dif_pos (show 0<c.rounds ∧ c.rounds≤A.names.size from ⟨J,K⟩)]
    have R : verifyRunDoc ((withBudget A c.rounds).compress H).compact (writeRunDoc Q)=.ok Q :=
      prepared_wire_replays C.compact c.model Q E
    simp only [fromOpt,Bind.bind,Except.bind,dif_pos Low,Pure.pure,Except.pure]
    rw [R]
    exact ⟨_,rfl⟩
  obtain ⟨W,V⟩ := Cert
  refine ⟨D,W,?_,V,rfl⟩
  unfold candidateCompact
  change (prepareRunModel C.compact c.model).map _=.ok D
  rw [E]
  rfl

def optimizeCompact (A : RawInput) : Except String CompactOptimalData :=
  if H : 0<A.names.size then
    match seek A H (A.names.size+1) 0 [] with
    | none => .error "internal bounded search failed"
    | some c => candidateCompact A H c
  else .ok ⟨0,none,[]⟩

theorem optimizeCompact_certified (A : RawInput) :
    ∃ D W, optimizeCompact A=.ok D ∧ checkCompactOptimal A D=.ok W ∧
      D.rounds=A.burningNumber := by
  by_cases H : 0<A.names.size
  · obtain ⟨c,E⟩ := seek_exists A H (A.names.size+1) 0 A.names.size [] (by omega)
      (by omega) (burns_card A)
    obtain ⟨_,End,M,P⟩ := seek_sound A H (A.names.size+1) 0 [] (Or.inl rfl) c E
    obtain ⟨D,W,F,G,_⟩ := candidateCompact_checked A H c (by omega) P M
    exact ⟨D,W,by simp [optimizeCompact,H,E,F],G,W.number⟩
  · let D : CompactOptimalData := ⟨0,none,[]⟩
    have V : ∃ W, checkCompactOptimal A D=.ok W := by
      simp [checkCompactOptimal,H,D]
    obtain ⟨W,E⟩ := V
    exact ⟨D,W,by simp [optimizeCompact,H,D],E,W.number⟩

theorem compactOptimal_exists_iff (A : RawInput) (k : ℕ) :
    (∃ D W, D.rounds=k ∧ checkCompactOptimal A D=.ok W) ↔ k=A.burningNumber := by
  constructor
  · rintro ⟨D,W,E,_⟩
    exact E.symm.trans W.number
  · intro E
    obtain ⟨D,W,_,R,G⟩ := optimizeCompact_certified A
    exact ⟨D,W,G.trans E.symm,R⟩

#print axioms compactOptimal_exists_iff
#print axioms CompactOptimalChecked.number
#print axioms CompactOptimalChecked.printed
#print axioms optimizeCompact_certified
end BurningVerified.Named
