import RunPlanWire
import RunPointCover
import CompactOddCheck

namespace BurningVerified.HistoryIO
open Corridors Symbolic.Compact BurningOrdinary.Batch

theorem decoded_model_iff (P : GraphInput) (M : ModelCert) :
    (∃ D, decode P.net P.m M.branch M.values=some D) ↔ P.accept M=true := by
  have E := decode_iff_numbered P.net P.m M.branch M.values
  unfold Symbolic.Compact.IO.Input.accept Symbolic.Compact.IO.Input.systems
  cases F : decode P.net P.m M.branch M.values with
  | none =>
    simp only [F,Option.isSome_none,Bool.false_eq_true] at E
    cases G : (emitNumbered P.net P.m)[M.branch]? with
    | none => simp
    | some A =>
      have X : ¬ Symbolic.check A M.values=true := fun H => E.mpr ⟨A,G,H⟩
      exact ⟨by simp,fun H => (X H).elim⟩
  | some D =>
    have Q := E.mp (by simp [F])
    obtain ⟨A,K,J⟩ := Q
    simp [K,J]

theorem recoverPlan_iff_burnable (P : GraphInput) :
    (∃ M Q, prepareRunModel P M=.ok Q) ↔
    ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  rw [← P.checked_iff]
  simp only [prepareRunModel_exact,decoded_model_iff]

theorem recoverSequence_iff_burnable (P : GraphInput) (limit : ℕ) :
    (∃ M seq, expandRunModel P M limit=.ok seq) ↔
      P.net.numberVertices≤limit ∧
      ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  rw [← P.checked_iff]
  simp only [expandRunModel_exact,decoded_model_iff]
  constructor
  · rintro ⟨M,B,Good⟩
    exact ⟨B,M,Good⟩
  · rintro ⟨B,M,Good⟩
    exact ⟨M,B,Good⟩

#print axioms recoverPlan_iff_burnable
#print axioms recoverSequence_iff_burnable
end BurningVerified.HistoryIO

namespace BurningVerified.Symbolic.Compact
open Corridors BurningOrdinary.Batch BurningPartition
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c}

theorem decodedSources_unique_radii (D : Payload C) (V : D.valid G m) :
    ((decodedSources G D V).map Source.r).Nodup := by
  have I := (payload_intlayout G D V).2.2.2.1
  have inj : Function.Injective (fun i => (D.r i).toNat) := I
  have L : ((decodedSources G D V).map Source.r) =
      (List.finRange C.q).map (fun i => (D.r i).toNat) := by
    simp only [decodedSources,sources,List.map_map,Function.comp_def]
    rw [List.attach_map_val (l:=layout C.tag) (f:=fun b => b.r.eval (layoutVal (fun i => (D.x i).toNat) (fun i => (D.r i).toNat)))]
    simp [layout,layoutVal,List.map_ofFn,List.ofFn_eq_map]
    intro i
    rfl
  rw [L]
  exact (List.nodup_finRange _).map inj

theorem singletonRadii_positive (xs : List (Fin m)) :
    ∀ r∈singletonRadii xs,r.lo<r.hi := by
  intro r R
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp R
  exact Nat.lt_succ_self a

theorem compressTail_positive (D : Payload C) (V : D.valid G m) (rows : List (List Run))
    (E : compressTail G D V=some rows) : ∀ rs∈rows,∀ r∈rs,r.lo<r.hi := by
  unfold compressTail at E
  cases F : oddCompact (holes G D V) m (tailN C) (tailExponent C) (suffixDemand D) with
  | none => simp [F] at E
  | some out =>
    rw [F] at E
    obtain rfl := Option.some.inj E
    intro rs R
    rcases List.mem_append.mp R with R|R
    · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp R
      exact singletonRadii_positive xs
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp R
      unfold oddCompact at F
      exact BurningPartition.CompactCheck.exactCompact_positive _ _ _ _ _ _ _ F i

theorem compressedOwner_positive (D : Payload C) (V : D.valid G m) (R : Fin c → List Run)
    (E : compressedOwner G D V=some R) : ∀ e r,r∈R e → r.lo<r.hi := by
  unfold compressedOwner at E
  split at E
  · obtain rfl := Option.some.inj E
    intro e
    exact singletonRadii_positive _
  · cases F : compressTail G D V with
    | none => simp [F] at E
    | some rows =>
      rw [F] at E
      obtain rfl := Option.some.inj E
      intro e
      change ∀ r∈(rows[C.order.idxOf e]?).getD [],r.lo<r.hi
      cases K : rows[C.order.idxOf e]? with
      | none => simp
      | some xs => exact compressTail_positive G D V rows F xs (List.mem_of_getElem? K)

end BurningVerified.Symbolic.Compact

namespace BurningVerified.HistoryIO
open Corridors Symbolic.Compact BurningOrdinary.Batch

theorem prepared_replays (P : GraphInput) (M : ModelCert) (Q : RunModelPlan P)
    (E : prepareRunModel P M=.ok Q) : P.net.checkRunPlan P.m Q.sources Q.rows=true := by
  unfold prepareRunModel at E
  split at E
  · contradiction
  · rename_i D K
    split at E
    · contradiction
    · rename_i rows F
      obtain rfl := Except.ok.inj E
      let J := decode_valid P.net P.m M.branch M.values K
      have A := compressedOwner_valid P.net D.2 J.2 (List.mem_of_getElem? J.1) rows F
      exact P.net.checkRunPlan_complete _ _ A.1 A.2
        (compressedOwner_positive P.net D.2 J.2 rows F)
        (decodedSources_unique_radii P.net D.2 J.2)

#print axioms prepared_replays
end BurningVerified.HistoryIO

namespace BurningVerified.HistoryIO

theorem prepared_wire_replays (P : GraphInput) (M : ModelCert) (Q : RunModelPlan P)
    (E : prepareRunModel P M=.ok Q) :
    verifyRunDoc P (writeRunDoc Q)=.ok Q :=
  verifyRunDoc_writeRunDoc P Q (prepared_replays P M Q E)

#print axioms prepared_wire_replays
end BurningVerified.HistoryIO

namespace BurningVerified.HistoryIO
open Corridors BurningOrdinary.Batch

def RunModelPlan.pointQuery {P : GraphInput} (W : RunModelPlan P) (e : Fin P.c) (x : ℕ) :
    Option (ℕ × P.net.Vertex) :=
  let a := P.net.gapStart P.m W.sources [] e
  let n := P.net.gapLength P.m W.sources [] e
  if a≤x ∧ x<a+n then
    (pointRadiusRuns (x-a) (W.rows e)).map fun q => (q,W.center q)
  else none

theorem RunModelPlan.pointQuery_sound_complete {P : GraphInput} (W : RunModelPlan P)
    (e : Fin P.c) (x : ℕ) :
    (P.net.uncovered W.sources e x ↔
      ∃ q<P.m, ∃ a, W.pointQuery e x=some (q,a) ∧
        a=W.center q ∧ Ball P.net.Edge q a (P.net.site e x)) := by
  have G := P.net.uncovered_exact P.m W.valid.ready W.valid.contact [] e x
  constructor
  · intro U
    obtain ⟨q,Q,I,B⟩ := P.net.uncovered_radius_query (.inl P.mark0) W.bounds W.valid e x U
    exact ⟨q,Q,W.center q,by simp [pointQuery,G.mp U,I],rfl,B⟩
  · rintro ⟨q,Q,a,U,_,_⟩
    apply G.mpr
    
    simp [pointQuery] at U
    exact U.1

#print axioms RunModelPlan.pointQuery_sound_complete
end BurningVerified.HistoryIO
