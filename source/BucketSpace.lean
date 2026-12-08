import BucketBridge
import CompactPayload

namespace BurningVerified.Volume
open scoped BigOperators

theorem sameDepth_cons {n : ℕ} (d : ℕ) (key : CompactKey n) (C : CompactCache n) :
    sameDepth d (key::C) = if key.1=d then key.2::sameDepth d C else sameDepth d C := by
  by_cases E : key.1=d <;> simp [sameDepth,E]

theorem sameDepth_length_split {n : ℕ} (k : ℕ) (C : CompactCache n)
    (V : ∀ key∈C,key.1≤k) :
    (∑ d ∈ Finset.range (k+1), (sameDepth d C).length)=C.length := by
  induction C with
  | nil => simp [sameDepth]
  | cons key C I =>
    have H : key.1∈Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (V key (by simp)))
    have E : ∀ d, (sameDepth d (key::C)).length =
        (if d=key.1 then 1 else 0)+(sameDepth d C).length := by
      intro d
      by_cases Z : d=key.1
      · subst d
        simp [sameDepth_cons,Nat.add_comm]
      · simp [sameDepth_cons,Z,Ne.symm Z]
    simp_rw [E,Finset.sum_add_distrib]
    rw [I (fun x X => V x (by simp [X]))]
    simp [H,Nat.add_comm]

theorem BucketRep.index_bound {n k : ℕ} {B : DepthBucket n} {C : CompactCache n}
    (H : BucketRep k B C) (key : CompactKey n) (M : key∈C) : key.1≤k := by
  have D : key.2∈sameDepth key.1 C := by
    apply List.mem_filterMap.mpr
    exact ⟨key,M,by simp⟩
  rw [← H.2.2] at D
  by_contra T
  have X : ¬key.1<B.cells.size := by rw [H.1]; omega
  simp [DepthBucket.atDepth,Array.getElem?_eq_none (Nat.le_of_not_gt X)] at D

theorem BucketRep.count_buckets {n k : ℕ} {B : DepthBucket n} {C : CompactCache n}
    (H : BucketRep k B C) : (∑ d ∈ Finset.range B.cells.size, (B.atDepth d).length)=B.count := by
  simp_rw [H.1,H.2.2,H.2.1]
  exact sameDepth_length_split k C H.index_bound

theorem bucketRoot_capacity {n : ℕ} (cut : ResidualCut n) (S : SafeCut cut) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    let B := (bucketRoot cut cap rows U).cache
    (∑ d ∈ Finset.range B.cells.size,(B.atDepth d).length)≤cap := by
  have E := (bucketRoot_reference cut cap rows U).2.2.count_buckets
  dsimp only
  rw [E]
  exact (bucketRoot_report cut S cap rows U).2.2

theorem probeScan_candidate_eq {σ α β : Type} (f : α→σ→ProbeRun σ β)
    (xs : List α) (C : σ) (H : ∀ a∈xs,∀ D,(f a D).candidateTests=(f a D).setTests) :
    (probeScan f xs C).candidateTests=(probeScan f xs C).setTests := by
  induction xs generalizing C with
  | nil => rfl
  | cons a xs I =>
    by_cases E : (f a C).answer=none
    · simp [probeScan,E,H a (by simp) C,I (f a C).cache (fun x X => H x (by simp [X]))]
    · have ⟨y,Y⟩ := Option.ne_none_iff_exists'.mp E
      simpa [probeScan,Y] using H a (by simp) C

theorem bucketCandidates_eq {n : ℕ} (cut : ResidualCut n) (cap : ℕ) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) (B : DepthBucket n) :
    let R := probeSearch (bucketProbeOps cap) cut rows d U B
    R.candidateTests=R.setTests := by
  induction rows generalizing d U B with
  | nil => rfl
  | cons row rows I =>
    by_cases P : (B.probe (d,U)).1=true
    · simp [probeSearch,bucketProbeOps,P]
    · by_cases E : cut (row::rows) U=true
      · simp [probeSearch,bucketProbeOps,P,E]
      · have X := probeScan_candidate_eq (fun (a : Fin n × Finset (Fin n)) D =>
          let R := probeSearch (bucketProbeOps cap) cut rows (d-1) (U\a.2) D
          {R with answer := R.answer.map (a.1::·)}) row B
          (fun a _ D => I (d-1) (U\a.2) D)
        simp only [probeSearch,show ((bucketProbeOps cap).lookup (d,U) B).1=(B.probe (d,U)).1 from rfl,
          if_neg P,if_neg E]
        exact congrArg ((B.probe (d,U)).2+·) X

#print axioms BucketRep.count_buckets
#print axioms bucketRoot_capacity
#print axioms bucketCandidates_eq
end BurningVerified.Volume
