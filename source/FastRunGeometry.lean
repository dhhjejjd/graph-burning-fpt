import FastRunPlacement
import FastBandEnd
import ThinSparseWire

namespace BurningVerified.FastRecovery
open BurningOrdinary.Batch Corridors HistoryIO Symbolic Symbolic.Thin BurningVerified.CapacityList
open Lean
set_option maxHeartbeats 1000000

def sourceHoles {P : GraphInput} (ss : List P.net.Source) : Finset ℕ := (ss.map Source.r).toFinset

def projectionSet {P : GraphInput} (ss : List P.net.Source) : RSet P.m :=
  asFin (sourceHoles ss)

def exactGaps {P : GraphInput} (ss : List P.net.Source) (e : Fin P.c) : ℕ :=
  P.net.gapLength P.m ss [] e

structure ProjectionOK (P : GraphInput) (ss : List P.net.Source) : Prop where
  size : ss.length≤P.h
  ranges : ∀ s∈ss,s.r<P.m
  inside : ∀ s∈ss,P.net.InteriorHome s.home
  different : (ss.map Source.r).Nodup
  contact : ∀ s∈ss,∃ a,Ball P.net.Edge s.r s.home.loc (.inl a)
  marks : ∀ a,∃ s∈ss,Ball P.net.Edge s.r s.home.loc (.inl a)

def checkProjection (P : GraphInput) (ss : List P.net.Source) : Bool :=
  decide (ss.length≤P.h ∧ (ss.map Source.r).Nodup) &&
  ss.all (fun s => decide (s.r<P.m) && strictHome s.home && P.net.contactCheck s) &&
  (List.finRange P.h).all (fun a => ss.any (fun s => P.net.markCheck s a))

theorem checkProjection_exact (P : GraphInput) (ss : List P.net.Source) :
    checkProjection P ss=true ↔ ProjectionOK P ss := by
  simp only [checkProjection,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    strictHome_exact,contactCheck_exact,markCheck_exact,List.mem_finRange,true_implies,List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨Q,U⟩,S⟩,M⟩
    exact ⟨Q,fun s A => (S s A).1.1,fun s A => (S s A).1.2,U,fun s A => (S s A).2,M⟩
  · intro A
    exact ⟨⟨⟨A.size,A.different⟩,fun s M => ⟨⟨A.ranges s M,A.inside s M⟩,A.contact s M⟩⟩,A.marks⟩

theorem projectionHoles {P : GraphInput} {ss : List P.net.Source} (A : ProjectionOK P ss) :
    asNat (projectionSet ss) = sourceHoles ss := by
  apply asNat_asFin
  intro r R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp R)
  exact A.ranges s S

def projectionPlacement (P : GraphInput) (ss : List P.net.Source) : Option (Fin P.c→List Run) :=
  recoverRows P.net P.m (projectionSet ss) (exactGaps ss)

def shortRowsOk {P : GraphInput} (R : Fin P.c→List Run) : Bool :=
  (List.finRange P.c).all fun e => if P.net.len e≤1 then (R e).isEmpty else true

theorem shortRowsOk_exact {P : GraphInput} (R : Fin P.c→List Run) :
    shortRowsOk R=true ↔ ∀ e,P.net.len e≤1→R e=[] := by
  simp only [shortRowsOk,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro H e E
    simpa [E,List.isEmpty_iff] using H e
  · intro H e
    by_cases E : P.net.len e≤1 <;> simp [E,H]

/-- Decode only the special-ball projection. Width, slacks, DP fees,
    large-bin allowances and branch identity from the solver are never
    used as trusted certificate data. -/
def prepareFast (P : GraphInput) (ss : List P.net.Source) : Except String (RunModelPlan P) :=
  if checkProjection P ss then
    match projectionPlacement P ss with
    | none => .error "packing failed for recomputed gaps"
    | some R =>
      if K : P.net.checkRunPlan P.m ss R=true then
        if shortRowsOk R then
          let A := P.net.checkRunPlan_sound ss R K
          .ok ⟨ss,R,A.1,A.2⟩
        else .error "short corridor row not empty"
      else .error "recovered rows did not pass interval verifier"
  else .error "invalid special-ball projection"

theorem checked_place {P : GraphInput} {ss : List P.net.Source} {R : Fin P.c→List Run}
    (A : ProjectionOK P ss) (B : RealRows P.net P.m (asNat (projectionSet ss)) (exactGaps ss) R) :
    P.net.checkRunPlan P.m ss R=true := by
  have Range (e r) (U : r∈expandRuns (R e)) : r<P.m := (B.ready e r U).1
  have Maps (e) := boundedFin_values P.m (expandRuns (R e)) (Range e)
  have inRow (e : Fin P.c) (i : Fin P.m) (I : i∈boundedFin P.m (expandRuns (R e))) :
      i.val∈expandRuns (R e) := Maps e ▸ List.mem_map_of_mem I
  apply P.net.checkRunPlan_complete ss R Range _ B.positive A.different
  refine ⟨A.ranges,A.marks,A.contact,List.inj_on_of_nodup_map A.different,?_,?_,?_,?_⟩
  · intro e i I s S E
    have W := (B.ready e i.val (inRow e i I)).2
    rw [projectionHoles A] at W
    apply W
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,S,E⟩)
  · exact fun e f i E F => B.separate e f i.val (inRow e i E) (inRow f i F)
  · intro e
    have Q := B.enough e
    rw [←runMass_expand,←Maps e] at Q
    change P.net.gapLength P.m ss [] e ≤
      (((boundedFin P.m (expandRuns (R e))).map Fin.val).map BurningOrdinary.odd).sum at Q
    rw [List.map_map] at Q
    exact Q
  · intro e
    apply List.Nodup.of_map Fin.val
    rw [Maps]
    exact B.distinct e

theorem prepareFast_returns (P : GraphInput) (ss : List P.net.Source) (V : ProjectionOK P ss)
    (F : Fit (projectionSet ss) (amounts (tagDemand P.net (exactGaps ss)))) :
    ∃ Q, prepareFast P ss=.ok Q := by
  obtain ⟨R,E,B⟩ := recoverRows_build P.net _ _ F (fun e Z => P.net.gap_short ss e (Nat.not_lt_of_ge Z))
  have K : projectionPlacement P ss=some R := E
  have C := checked_place V B
  have D := (shortRowsOk_exact R).mpr B.short
  have H := (checkProjection_exact P ss).mpr V
  obtain ⟨LB,LV⟩ := P.net.checkRunPlan_sound ss R C
  exact ⟨⟨ss,R,LB,LV⟩,by simp [prepareFast,H,K,C,D]⟩

theorem prepareFast_desc (P : GraphInput) {ss : List P.net.Source} {Q : RunModelPlan P}
    (A : prepareFast P ss=.ok Q) :
    Q.sources=ss ∧ ProjectionOK P ss ∧ shortRowsOk Q.rows=true ∧
      P.net.checkRunPlan P.m ss Q.rows=true := by
  by_cases H : checkProjection P ss=true
  · rw [prepareFast,if_pos H] at A
    cases K : projectionPlacement P ss with
    | none => rw [K] at A; contradiction
    | some rows =>
      rw [K] at A
      by_cases C : P.net.checkRunPlan P.m ss rows=true
      · by_cases D : shortRowsOk rows=true
        · simp only [dif_pos C,if_pos D] at A
          obtain rfl := Except.ok.inj A
          exact ⟨rfl,(checkProjection_exact P ss).mp H,D,C⟩
        · simp [C,D] at A
      · simp [C] at A
  · rw [prepareFast,if_neg H] at A
    contradiction

theorem prepareFast_wire (P : GraphInput) {ss : List P.net.Source} {Q : RunModelPlan P}
    (A : prepareFast P ss=.ok Q) : verifyThinRunDoc P (writeRunDoc Q)=.ok Q := by
  obtain ⟨R,D,S,C⟩ := prepareFast_desc P A
  have W : verifyRunDoc P (writeRunDoc Q)=.ok Q := verifyRunDoc_writeRunDoc P Q (R.symm ▸ C)
  have E : Q.sources.all (fun s => strictHome (P:=P) s.home)=true := by
    rw [R]
    exact List.all_eq_true.mpr (fun s H => (strictHome_exact s.home).mpr (D.inside s H))
  have U : shortEmpty Q=true := S
  unfold verifyThinRunDoc
  have N : ReplayJson.natKey (writeRunDoc Q) "vertices"=.ok P.net.numberVertices := rfl
  simp [N,W,E,U,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms checked_place
#print axioms prepareFast_returns
#print axioms prepareFast_wire

end BurningVerified.FastRecovery
