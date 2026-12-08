import ThinRunSize
import ThinRunRaw

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList BurningOrdinary.Batch HistoryIO
open scoped BigOperators

/-- Numeric preparation does not merely find another valid packing:
    ordinary radii expand to precisely the old per-corridor lists, in order. -/
theorem prepared_same_original (P : GraphInput) (M : ModelCert) (W : RunModelPlan P)
    (E : prepareRunModel P M=.ok W) (limit : ℕ)
    (V : P.net.numberVertices≤limit) (R : P.m≤limit) :
    expand P M limit=.ok (P.net.generateFrom P.m W.plan) := by
  have A : ¬(limit<P.net.numberVertices ∨ limit<P.m) := by omega
  unfold prepareRunModel at E
  split at E
  · contradiction
  · rename_i D K
    split at E
    · contradiction
    · rename_i rows J
      obtain rfl := Except.ok.inj E
      let H := (decode_valid P.net K).2
      have F : compressedOwner P.net D.2 H=some rows := J
      unfold compressedOwner at F
      cases T : compressGroups P.net D.2 H with
      | none => rw [T] at F; contradiction
      | some groups =>
        rw [T] at F
        obtain rfl := (Option.some.inj F).symm
        let old := groups.map fun ls => boundedFin P.m (expandRuns ls)
        have S : fullGroups P.net D.2 H=some old := by
          have Eq := compressGroups_exact P.net D.2 H
          rw [T] at Eq
          exact Eq.symm
        rw [expand,if_neg A]
        split
        · rename_i N
          rw [K] at N
          contradiction
        · rename_i D' E'
          have EqD := Option.some.inj (E'.symm.trans K)
          subst D'
          change (match fullGroups P.net D.2 H with
           | none => .error "ordinary placement failed"
           | some gs => .ok (P.net.generateFrom P.m (P.net.assignedPlan P.m (.inl P.mark0)
               (decodedSources P.net D.2 H) (owner P.net (Compact.groupOwner gs D.1.order))))) =
            Except.ok (P.net.generateFrom P.m (P.net.runAssignedPlan P.m (.inl P.mark0)
              (decodedSources P.net D.2 H) (runOwner P.net (Compact.graphRunOwner groups D.1.order))))
          rw [S]
          have BB : ∀ e q,q∈expandRuns (runOwner P.net (Compact.graphRunOwner groups D.1.order) e) → q<P.m :=
            (compressedOwner_valid P.net D.2 H
              (List.mem_of_getElem? (decode_valid P.net K).1)
              (runOwner P.net (Compact.graphRunOwner groups D.1.order)) J).1
          rw [P.net.runAssignedPlan_exact _ _ _ _ BB]
          have Eq : (fun e => boundedFin P.m (expandRuns (runOwner P.net (Compact.graphRunOwner groups D.1.order) e))) =
              owner P.net (Compact.groupOwner old D.1.order) := by
            funext e
            exact runOwner_back P.net groups D.1.order e
          rw [Eq]

theorem envelope_additive (p q k m : ℕ) :
    envelope p q k m=envelope p q k 0+p*p*logCredit (m^2) := by
  have E : logCredit (0^2)=0 := by decide
  simp only [envelope,E]
  ring

def paperConstant (h p : ℕ) : ℕ :=
  (Finset.range (h+1)).sup fun q => (Finset.range (p+1)).sup fun k => envelope p q k 0

theorem prepared_uniform_size (P : GraphInput) (M : ModelCert) (W : RunModelPlan P)
    (K : prepareRunModel P M=.ok W) :
    W.sources.length≤P.h ∧ (∑ e,(W.rows e).length)≤
      paperConstant P.h (dim P.net)+(dim P.net)^2*logCredit (P.m^2) := by
  obtain ⟨D,J,Q,X⟩ := prepared_size P M W K
  obtain ⟨a,_,b⟩ := choice_arith P.net (List.mem_of_getElem? (decode_valid P.net J).1)
  refine ⟨Q.trans_le a,?_⟩
  apply X.trans
  rw [envelope_additive]
  simp only [pow_two]
  apply Nat.add_le_add_right
  exact
    (Finset.le_sup (f:=fun k => envelope (dim P.net) D.1.q k 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le b))).trans
    (Finset.le_sup (f:=fun q => (Finset.range (dim P.net+1)).sup fun k =>
       envelope (dim P.net) q k 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le a)))

theorem prepared_endpoints (P : GraphInput) (M : ModelCert) (W : RunModelPlan P)
    (E : prepareRunModel P M=.ok W) : ∀ e r,r∈W.rows e → r.lo<r.hi ∧ r.hi≤P.m := by
  unfold prepareRunModel at E
  split at E
  · contradiction
  · rename_i D K
    split at E
    · contradiction
    · rename_i rows F
      obtain rfl := Except.ok.inj E
      let H := decode_valid P.net K
      have ⟨B,_,V,_⟩ := compressedOwner_valid P.net D.2 H.2 (List.mem_of_getElem? H.1) rows F
      intro e r R
      have L := V e r R
      have S : r.hi-1∈expandRuns (rows e) := List.mem_flatMap.mpr
        ⟨r,R,(expand_mem r _).mpr ⟨by omega,by omega⟩⟩
      have Y := B e _ S
      exact ⟨L,by omega⟩

#print axioms prepared_same_original
#print axioms prepared_uniform_size
#print axioms prepared_endpoints
end BurningVerified.Symbolic.Thin

namespace BurningVerified.Named
open Symbolic HistoryIO Lean

theorem checkRawRun_iff_burnable {A : RawInput} (C : Compression A) :
    (∃ j Q,checkRawRun C j=.ok Q) ↔
    ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  constructor
  · rintro ⟨j,Q,H⟩
    exact checkRawRun_sound C j Q H
  · intro B
    let I := checkedEquiv C.compact.net A.arcs C.f C.iso
    have E (x y : Fin A.names.size) : A.edge x y ↔ C.compact.net.Edge (I x) (I y) :=
      ((isoCheck_iff C.compact.net A.arcs C.f).mp C.iso).2 x y
    rw [← C.budget] at B
    have S := (burns_iff_equiv I E C.compact.m).mp B
    obtain ⟨M,Q,H⟩ := (Thin.recoverPlan_iff_burnable C.compact).mpr S
    exact ⟨writeRawRun C Q,Q,checkRawRun_complete C M Q H⟩

#print axioms checkRawRun_iff_burnable
end BurningVerified.Named
