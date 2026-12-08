import ThinRunWire
import CompactOddSize

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList BurningOrdinary BurningOrdinary.Batch BurningPartition HistoryIO
open scoped BigOperators
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

/-- Use the exponent of the actual matrix branch, not the exponent that
    would be independently chosen for the realized number of holes. -/
theorem oddCompact_count_at (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1)→ℕ)
    (S : Scope H m p n D) (B : Fin (p+1)→List Run) (E : oddCompact H m p n D=some B) :
    let K := 2*2^n
    (∑ i,(B i).length)≤K+(p+1)*(H.card+K/2+1+(p+1)*logCredit (m^2)) := by
  obtain ⟨R,A,Dm,U⟩ := S
  obtain ⟨O,F,Perm,_,_⟩ := oddRun_ok H m p n D R A Dm U
  have Q := oddCompact_expand H m p n D
  rw [E,F] at Q
  have Same : expandGroups B=O := Option.some.inj Q
  let V := m^2-∑ x∈H,odd x
  let N : Fin (p+1)→ℕ := Fin.lastCases
    (D (Fin.last p)+(V-∑ i,D i)) (fun i => D i.castSucc)
  have NX : ∑ i,N i=V := by
    rw [Fin.sum_univ_castSucc]
    simp only [N,Fin.lastCases_castSucc,Fin.lastCases_last]
    have Dsum := Fin.sum_univ_castSucc D
    change ∑ i,D i≤V at U
    omega
  have Cap (i : Fin (p+1)) : N i≤m^2 := by
    have P : N i≤∑ j,N j := Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [NX] at P
    exact P.trans (Nat.sub_le ..)
  change exactCompact H p n (2*2^n) m N=some B at E
  exact CompactSize.exactCompact_count H p n _ m N B E A rfl Cap (Same.symm ▸ Perm)

def recordCount (rows : List (List Run)) : ℕ :=
  (rows.map List.length).sum

def envelope (p q k m : ℕ) : ℕ :=
  let policy := verifiedPolicy (p-1)
  let Q := policy.atIndex q k
  let K := 2*2^(policy.exponent Q)
  (policy.headCaps q k).sum+K+p*(Q+K/2+1+p*logCredit (m^2))

theorem singleton_record_count (xs : List (List (Fin m))) :
    recordCount (xs.map Compact.singletonRadii)=xs.flatten.length := by
  simp [recordCount,Compact.singletonRadii,singletons,List.length_flatten,List.map_map,Function.comp_def]

theorem run_count_bound (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    {groups : List (List Run)} (E : compressGroups G D H=some groups) :
    recordCount groups≤envelope (dim G) C.q C.cut m := by
  let p := dim G
  let pol := verifiedPolicy (p-1)
  let Q := pol.atIndex C.q C.cut
  let K := 2*2^(pol.exponent Q)
  let slots := (pol.headCaps C.q C.cut).sum
  have S : (decodedGroups m D).flatten.length≤slots :=
    (decoded_groups_card_bound G D H).trans (Compact.sum_clipped_cap m _)
  by_cases T : C.cut=p
  · simp only [compressGroups,show C.cut=dim G from T,if_true,Option.some.injEq] at E
    subst groups
    rw [singleton_record_count]
    change (decodedGroups m D).flatten.length≤slots+K+p*(Q+K/2+1+p*logCredit (m^2))
    omega
  · have J : C.cut<p := Nat.lt_of_le_of_ne (choice_arith G HC).2.2 T
    have F : compressTail G D H=some groups := by simpa [compressGroups,T,p] using E
    unfold compressTail at F
    cases P : oddCompact (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D) with
    | none => simp [P] at F
    | some A =>
      rw [P] at F
      obtain rfl := Option.some.inj F
      have W := oddCompact_count_at (holes G D H) m (tailN C) (tailExponent C) (suffixDemand D)
        ⟨holes_in_range G D H,tail_exponent_ok G D H J,tail_demand_ok G D H HC J,
          tail_budget_ok G D H HC J⟩ A P
      have Hh : (holes G D H).card≤Q := holes_card_budget G D H
      have U : tailN C+1≤p := by unfold tailN; omega
      have N : K+(tailN C+1)*((holes G D H).card+K/2+1+
          (tailN C+1)*logCredit (m^2))≤K+p*(Q+K/2+1+p*logCredit (m^2)) := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul U
        have Y := Nat.mul_le_mul_right (logCredit (m^2)) U
        omega
      have WC : (∑ i,(A i).length)≤K+p*(Q+K/2+1+p*logCredit (m^2)) :=
        W.trans N
      change recordCount ((decodedGroups m D).map Compact.singletonRadii++List.ofFn A)≤
        slots+K+p*(Q+K/2+1+p*logCredit (m^2))
      have Z : recordCount ((decodedGroups m D).map Compact.singletonRadii++List.ofFn A)=
          (decodedGroups m D).flatten.length+∑ i,(A i).length := by
        simp only [recordCount,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
        exact congrArg (fun a => a+∑ i,(A i).length) (singleton_record_count (decodedGroups m D))
      rw [Z]
      omega

#print axioms oddCompact_count_at
#print axioms run_count_bound
end BurningVerified.Symbolic.Thin

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList BurningOrdinary.Batch HistoryIO
open scoped BigOperators
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

theorem runOwner_at (get : Fin (dim G)→List Run) (j : Fin (dim G)) :
    runOwner G get (edgeAt G j)=get j := by
  have N : (longIds G).Nodup := (List.nodup_finRange c).filter _
  have E : (longIds G).idxOf (edgeAt G j)=j.val := by
    change (longIds G).idxOf ((longIds G)[j.val]'j.isLt)=j.val
    exact N.idxOf_getElem j.val j.isLt
  simp [runOwner,E,j.isLt,Fin.eta]

theorem record_remap (groups : List (List Run)) (order : List (Fin (dim G)))
    (P : order.Perm (List.finRange (dim G))) (L : groups.length=dim G) :
    (∑ e,(runOwner G (Compact.graphRunOwner groups order) e).length)=recordCount groups := by
  let f := fun e => (runOwner G (Compact.graphRunOwner groups order) e).length
  let g := fun j => (Compact.graphRunOwner groups order j).length
  have A : (∑ e ∈ Finset.univ.image (edgeAt G), f e)=∑ e,f e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ N
    have K : G.len e≤1 := by
      by_contra! T
      obtain ⟨j,E⟩ := edgeAt_surjective_long G ⟨e,T⟩
      exact N (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,E⟩)
    simp [f,runOwner_short G _ K]
  rw [← A,Finset.sum_image (fun a _ b _ E => edgeAt_injective G E)]
  have F : (fun j => f (edgeAt G j))=g := by
    funext j
    simp [f,g,runOwner_at]
  change (∑ j,f (edgeAt G j))=_
  rw [F,← List.sum_ofFn,List.ofFn_eq_map]
  have OL : order.length=dim G := by simpa using P.length_eq
  have N := P.nodup_iff.mpr (List.nodup_finRange _)
  have B : order.map (Compact.graphRunOwner groups order)=groups := by
    apply List.ext_getElem?
    intro j
    by_cases E : j<order.length
    · have X := N.idxOf_getElem j E
      rw [List.getElem?_map,getElem?_pos order j E]
      simp only [Option.map_some,Compact.graphRunOwner,X]
      have K : j<groups.length := by omega
      rw [getElem?_pos groups j K]
      rfl
    · have K : groups.length≤j := by omega
      simp [List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt E),List.getElem?_eq_none K]
  have W := congrArg (fun (xs : List (List Run)) => (xs.map List.length).sum) B
  simp only [List.map_map] at W
  exact (P.map g).sum_eq.symm.trans W

theorem compressedOwner_size (D : Payload C) (H : PayloadOK G (m:=m) D) (HC : C∈choices G)
    {R : Fin c→List Run} (E : compressedOwner G D H=some R) :
    (∑ e,(R e).length)≤envelope (dim G) C.q C.cut m := by
  obtain ⟨old,A,OK⟩ := fullGroups_ok G D H HC
  unfold compressedOwner at E
  cases X : compressGroups G D H with
  | none => simp [X] at E
  | some groups =>
    rw [X] at E
    obtain rfl := Option.some.inj E
    have M := compressGroups_exact G D H
    rw [X,A] at M
    have Z : (groups.map (fun rs => boundedFin m (expandRuns rs)))=old := Option.some.inj M
    have L : groups.length=dim G := by simpa using (congrArg List.length Z).trans OK.length
    rw [record_remap G groups C.order (choice_arith G HC).2.1 L]
    exact run_count_bound G D H HC X

theorem prepared_size (P : GraphInput) (M : ModelCert) (W : RunModelPlan P)
    (E : prepareRunModel P M=.ok W) :
    ∃ D,decode P.net P.m M.branch M.values=some D ∧
      W.sources.length=D.1.q ∧
      (∑ e,(W.rows e).length)≤envelope (dim P.net) D.1.q D.1.cut P.m := by
  unfold prepareRunModel at E
  split at E
  · contradiction
  · rename_i D K
    split at E
    · contradiction
    · rename_i rows A
      obtain rfl := Except.ok.inj E
      let J := decode_valid P.net K
      refine ⟨D,K,?_,compressedOwner_size P.net D.2 J.2 (List.mem_of_getElem? J.1) A⟩
      simp [decodedSources,sources,layout]

#print axioms record_remap
#print axioms compressedOwner_size
#print axioms prepared_size
end BurningVerified.Symbolic.Thin
