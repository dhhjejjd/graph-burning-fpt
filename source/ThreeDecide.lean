import PairOptimal

namespace BurningVerified.Volume
open HistoryEngine

def taggedBalls {n : ℕ} (edge : Fin n → Fin n → Bool) (r : ℕ) :
    List (Fin n × Finset (Fin n)) :=
  (List.finRange n).map fun c => (c,ballSet edge c r)

def missing {n : ℕ} (c d : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (c∪d)

def chooseThreePair {n : ℕ} (edge : Fin n → Fin n → Bool) : Option (Fin n × Fin n) :=
  let big := taggedBalls edge 2
  let small := taggedBalls edge 1
  big.findSome? fun c =>
    (small.find? fun d => decide ((missing c.2 d.2).card≤1)).map fun d => (c.1,d.1)

theorem taggedBall_exact {n : ℕ} (edge : Fin n → Fin n → Bool) (r : ℕ)
    (x : Fin n × Finset (Fin n)) :
    x∈taggedBalls edge r ↔ x.2=ballSet edge x.1 r := by
  rcases x with ⟨c,S⟩
  constructor
  · intro H
    obtain ⟨v,_,X⟩ := List.mem_map.mp H
    cases X
    rfl
  · intro H
    change S=ballSet edge c r at H
    subst S
    exact List.mem_map_of_mem (by simp)

theorem chooseThreePair_some {n : ℕ} (edge : Fin n → Fin n → Bool) (c d : Fin n)
    (H : chooseThreePair edge=some (c,d)) :
    (missing (ballSet edge c 2) (ballSet edge d 1)).card≤1 := by
  obtain ⟨p,P,W⟩ := List.exists_of_findSome?_eq_some H
  have E := (taggedBall_exact edge 2 p).mp P
  cases F : (taggedBalls edge 1).find? (fun q => decide ((missing p.2 q.2).card≤1)) with
  | none => simp [F] at W
  | some q =>
    rw [F] at W
    obtain ⟨C,D⟩ : p.1=c ∧ q.1=d := by simpa using Option.some.inj W
    have M := (taggedBall_exact edge 1 q).mp (List.mem_of_find?_eq_some F)
    have T : decide ((missing p.2 q.2).card≤1)=true :=
      List.find?_some (p := fun (q : Fin n × Finset (Fin n)) => decide ((missing p.2 q.2).card≤1)) F
    have N := of_decide_eq_true T
    simpa [E,M,C,D] using N

theorem chooseThreePair_none {n : ℕ} (edge : Fin n → Fin n → Bool)
    (H : chooseThreePair edge=none) (c d : Fin n) :
    1<(missing (ballSet edge c 2) (ballSet edge d 1)).card := by
  have M : (c,ballSet edge c 2)∈taggedBalls edge 2 := (taggedBall_exact edge 2 _).mpr rfl
  have N : (d,ballSet edge d 1)∈taggedBalls edge 1 := (taggedBall_exact edge 1 _).mpr rfl
  have R := List.findSome?_eq_none_iff.mp H _ M
  cases F : (taggedBalls edge 1).find? (fun q =>
      decide ((missing (ballSet edge c 2) q.2).card≤1)) with
  | none =>
    have V := List.find?_eq_none.mp F _ N
    simpa [not_le] using V
  | some q => simp [F] at R

def chooseLast {n : ℕ} (U : Finset (Fin n)) (z : Fin n) : Fin n :=
  ((List.finRange n).find? fun v => decide (v∈U)).getD z

theorem chooseLast_eq {n : ℕ} (U : Finset (Fin n)) (z v : Fin n)
    (H : U.card≤1) (V : v∈U) : v=chooseLast U z := by
  let : Nonempty (Fin n) := ⟨z⟩
  obtain ⟨w,W⟩ := Finset.card_le_one_iff_subset_singleton.mp H
  unfold chooseLast
  cases E : (List.finRange n).find? (fun x => decide (x∈U)) with
  | none => have X := List.find?_eq_none.mp E v (by simp); simp [V] at X
  | some u =>
    have T : decide (u∈U)=true := List.find?_some (p := fun x => decide (x∈U)) E
    have Uu : u∈U := of_decide_eq_true T
    have Vw := Finset.mem_singleton.mp (W V)
    have Uw := Finset.mem_singleton.mp (W Uu)
    exact Vw.trans Uw.symm

def threePlan {n : ℕ} (edge : Fin n → Fin n → Bool) (z c d : Fin n) (i : ℕ) : Fin n :=
  if i=0 then c else if i=1 then d
  else chooseLast (missing (ballSet edge c 2) (ballSet edge d 1)) z

theorem threePlan_covers {n : ℕ} (edge : Fin n → Fin n → Bool)
    (z c d : Fin n) (H : (missing (ballSet edge c 2) (ballSet edge d 1)).card≤1) :
    coversBudget (fun a b => edge a b=true) 3 (threePlan edge z c d) := by
  intro v
  by_cases C : v∈ballSet edge c 2
  · exact ⟨0,by decide,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp (by simpa [threePlan] using C)⟩
  by_cases D : v∈ballSet edge d 1
  · exact ⟨1,by decide,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp (by simpa [threePlan] using D)⟩
  have M : v∈missing (ballSet edge c 2) (ballSet edge d 1) := by simp [missing,C,D]
  have Q := chooseLast_eq _ z v H M
  refine ⟨2,by decide,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp ?_⟩
  change v∈ballSet edge (threePlan edge z c d 2) 0
  simp [threePlan,ballSet,Q]

#print axioms chooseThreePair_some
#print axioms chooseThreePair_none
end BurningVerified.Volume

namespace BurningVerified.Named
open HistoryEngine Volume

/-- A complete constructive budget-three decision. Never uses the old solver. -/
def RawInput.solveThree (A : RawInput) : Option (List String) :=
  if H : 0<A.names.size then
    let edge := arcBool A.arcs
    (chooseThreePair edge).map fun p =>
      let F := run (List.finRange A.names.size) edge 3 (threePlan edge ⟨0,H⟩ p.1 p.2)
      (schedule F).map (fun c => A.names[c])
  else some []

theorem RawInput.solveThree_checked (A : RawInput) (ns : List String)
    (S : A.solveThree=some ns) : (withBudget A 3).checkNames ns=true := by
  unfold RawInput.solveThree at S
  by_cases H : 0<A.names.size
  · rw [dif_pos H] at S
    cases E : chooseThreePair (arcBool A.arcs) with
    | none => simp [E] at S
    | some p =>
      simp only [E,Option.map_some] at S
      obtain rfl := Option.some.inj S
      let plan := threePlan (arcBool A.arcs) ⟨0,H⟩ p.1 p.2
      let f := run (List.finRange A.names.size) (arcBool A.arcs) 3 plan
      have P := threePlan_covers _ ⟨0,H⟩ p.1 p.2 (chooseThreePair_some _ p.1 p.2 (by simpa using E))
      obtain ⟨T,L,B⟩ := run_ok (List.finRange A.names.size) (by simp) (arcBool A.arcs)
        (fun _ _ => Iff.rfl) 3 plan P
      have Len : (schedule f).length=f.t := by
        rw [schedule,List.length_map,List.length_reverse]
        exact legal_length L
      have Stamp : stamp 0 [] (schedule f)=f.past := schedule_stamp L
      refine ((withBudget A 3).checkNames_exact _).mpr ⟨schedule f,?_,?_,?_,?_⟩
      · exact A.readNames_roundtrip _
      · change (schedule f).length≤3
        rw [Len]
        exact T
      · change Legal A.edge (schedule f).length (stamp 0 [] (schedule f))
        rw [Len,Stamp]
        exact L
      · change ∀ v, Burned A.edge (schedule f).length (stamp 0 [] (schedule f)) v
        rw [Len,Stamp]
        exact B
  · rw [dif_neg H] at S
    obtain rfl := Option.some.inj S
    apply checkEmpty_sound
    have N : A.names.size=0 := by omega
    simp [checkEmpty,withBudget,Array.isEmpty,N]

theorem RawInput.solveThree_empty_iff (A : RawInput) :
    A.solveThree=none ↔ ¬burns A 3 := by
  constructor
  · intro S
    have H : 0<A.names.size := by
      by_contra H
      rw [RawInput.solveThree,dif_neg H] at S
      contradiction
    unfold RawInput.solveThree at S
    rw [dif_pos H] at S
    have N : chooseThreePair (arcBool A.arcs)=none := by simpa using S
    intro B
    obtain ⟨c,d,R⟩ := (three_iff_pair (arcBool A.arcs) ⟨0,H⟩ (fun _ _ => Iff.rfl)).mp B
    exact (not_le_of_gt (chooseThreePair_none _ N c d)) R
  · intro B
    cases Q : A.solveThree with
    | none => rfl
    | some ns =>
      obtain ⟨ss,_,T,L,C⟩ := ((withBudget A 3).checkNames_exact ns).mp (A.solveThree_checked ns Q)
      exact (B ⟨ss.length,T,_,L,C⟩).elim

/-- A certificate generator specialized to the exact optimum three.
    The upper decision is constructive, and its two-round lower check is
    exact. No integer-solver fallback is needed on either side. -/
def RawInput.solveExactThree (A : RawInput) : Option PairNamesData :=
  if A.pairBlocks 2 Finset.univ then A.solveThree.map (fun ns => ⟨3,ns,.all⟩) else none

theorem RawInput.solveExactThree_checked (A : RawInput) (D : PairNamesData)
    (H : A.solveExactThree=some D) :
    D.rounds=3 ∧ ∃ W, checkPairNames A D=.ok W := by
  unfold RawInput.solveExactThree at H
  split at H
  · rename_i P
    cases S : A.solveThree with
    | none => simp [S] at H
    | some ns =>
      rw [S] at H
      obtain rfl := Option.some.inj H
      have U := A.solveThree_checked ns S
      refine ⟨rfl,?_⟩
      simp only [checkPairNames,RawInput.volumeTarget,Bind.bind,Except.bind]
      rw [dif_pos (show A.pairBlocks (3-1) Finset.univ=true from P),dif_pos U]
      exact ⟨_,rfl⟩
  · contradiction

theorem RawInput.solveExactThree_spec (A : RawInput) :
    (∃ D, A.solveExactThree=some D) ↔ A.burningNumber=3 := by
  constructor
  · rintro ⟨D,H⟩
    obtain ⟨N,W,_⟩ := A.solveExactThree_checked D H
    exact W.number.symm.trans N
  · intro E
    obtain ⟨_,⟨i,W⟩,_,K⟩ := verifyHybrid_complete A
    change i=A.burningNumber at K
    rw [E] at K
    subst i
    have L := A.pairBlocks_two.mpr (W.lower 2 (by decide))
    obtain ⟨ss,_,_,P,Q⟩ := W.history
    have B : burns A 3 := ⟨3,by decide,_,P,Q⟩
    cases S : A.solveThree with
    | none => exact ((A.solveThree_empty_iff).mp S B).elim
    | some ns =>
      exact ⟨⟨3,ns,.all⟩,by simp [RawInput.solveExactThree,L,S]⟩

theorem RawInput.solveExactThree_json (A : RawInput) (D : PairNamesData)
    (H : A.solveExactThree=some D) :
    ∃ W : Sigma (CompactOptimalChecked A), verify33 A (writePairNames D)=.ok W ∧ W.1=3 := by
  obtain ⟨E,W,V⟩ := A.solveExactThree_checked D H
  refine ⟨⟨D.rounds,W⟩,?_,E⟩
  have K : (writePairNames D).getObjVal? "kind"=.ok (.str "optimal-pair-names") := rfl
  simp only [verify33,K,verifyPairNames,readPairNames_write,V,Bind.bind,Except.bind,Pure.pure,Except.pure]
  
#print axioms RawInput.solveExactThree_spec
#print axioms RawInput.solveExactThree_json
#print axioms RawInput.solveThree_checked
#print axioms RawInput.solveThree_empty_iff
end BurningVerified.Named
