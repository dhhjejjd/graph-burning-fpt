import FastRunLedger
import ThreeBandPacking

namespace BurningVerified.FastRecovery
open BurningBand BurningOrdinary.Batch BurningPartition BurningVerified.CapacityList
open scoped BigOperators

def middleRuns (H : Finset ℕ) : List ℕ → Option (Finset ℕ × List (List Run))
  | [] => some (H,[])
  | d::ds => do
    let A ← mediumBin H d
    let (T,rs) ← middleRuns (H∪A) ds
    pure (T,encodeSet A::rs)

theorem middleRuns_build {m Q : ℕ} (H : Finset ℕ) (ds : List ℕ)
    (Hrange : ∀ r∈H,r<m) (count : H.card+3*ds.length≤Q)
    (size : ∀ d∈ds,16*(Q+1)≤d ∧ d<m) :
    ∃ T rows, middleRuns H ds=some (T,rows) ∧ T.card≤H.card+3*ds.length ∧
      BurningBand.mass T=BurningBand.mass H+ds.sum ∧ H⊆T ∧
      (∀ r∈T,r<m) ∧ (∀ r∈realized rows,r∈T) ∧ Ledger H m ds rows := by
  induction ds generalizing H with
  | nil =>
    exact ⟨H,[],rfl,by simp,by simp,by rfl,Hrange,by simp [realized],Ledger.empty H m⟩
  | cons d ds ih =>
    obtain ⟨A,E⟩ := mediumBin_returns H d
    have D := size d List.mem_cons_self
    obtain ⟨Aready,Acard,Amass⟩ := mediumBin_valid (by omega) D.2 E
    have J : Disjoint H A := Finset.disjoint_left.mpr (fun r R U => (Aready r U).2 R)
    have C := Finset.card_union_le H A
    have L : (H∪A).card+3*ds.length≤Q := by simp only [List.length_cons] at count; omega
    have Ready : ∀ r∈H∪A,r<m := fun r R => (Finset.mem_union.mp R).elim
      (Hrange r) (fun U => (Aready r U).1)
    obtain ⟨T,rows,P,Ct,M,S,Rt,Used,Good⟩ := ih (H∪A) Ready L
      (fun d D => size d (List.mem_cons_of_mem _ D))
    have U : ∀ r∈realized [encodeSet A], r∈H∪A := by
      intro r R
      simp only [realized,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
        List.append_nil] at R
      exact Finset.mem_union_right _ ((encodeSet_mem _ _).mp R)
    have G := (singletonLedger Aready Amass.symm.le).append Good Finset.subset_union_left U
    refine ⟨T,encodeSet A::rows,by simp [middleRuns,E,P],?_,?_,
      Finset.subset_union_left.trans S,Rt,?_,G⟩
    · simp only [List.length_cons]
      omega
    · rw [M,BurningBand.mass,Finset.sum_union J]
      change BurningBand.mass H+ BurningBand.mass A+ds.sum = _
      rw [Amass,List.sum_cons,Nat.add_assoc]
    · intro r R
      have K : encodeSet A::rows = [encodeSet A]++rows := rfl
      rw [K,realized_append] at R
      exact (List.mem_append.mp R).elim (fun V => S (U r V)) (Used r)

def suffixRuns (H : Finset ℕ) (m : ℕ) (ds : List ℕ) : Option (List (List Run)) :=
  match ds with
  | [] => some []
  | d::ds =>
    (BurningPartition.checkedCompact H m ds.length (BurningVerified.CapacityList.profileOf (d::ds))).map List.ofFn

theorem suffixRuns_build {m p Q : ℕ} (H : Finset ℕ) (ds : List ℕ)
    (R : ∀ r∈H,r<m) (A : H.card≤Q) (L : ds.length≤p+1)
    (D : ∀ d∈ds,(2^BurningVerified.CapacityList.findExponent p Q)^2≤d)
    (B : ds.sum ≤ m^2-BurningBand.mass H) :
    ∃ rows, suffixRuns H m ds=some rows ∧ Ledger H m ds rows := by
  classical
  cases ds with
  | nil => exact ⟨[],rfl,Ledger.empty H m⟩
  | cons d ds =>
    let F := profileOf (d::ds)
    let n := findExponent ds.length H.card
    have P : ds.length≤p := by simp only [List.length_cons] at L; omega
    have pol := admissible_mono P A (findExponent_valid p Q)
    have exp : n ≤ findExponent p Q := findExponent_le_admissible _ _ _ pol
    have Budget : (∑ i,F i) ≤ m^2-∑ r∈H,BurningOrdinary.odd r := by
      rw [← List.sum_ofFn]
      rw [show List.ofFn F=d::ds from of_profileOf _]
      exact B
    have S : Scope H m ds.length n F := by
      refine ⟨fun r J => Finset.mem_range.mpr (R r J),findExponent_valid ..,?_,Budget⟩
      intro i
      have Q' := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mpr exp
      exact (Nat.pow_le_pow_left Q' 2).trans (D _ (List.getElem_mem i.isLt))
    obtain ⟨rows,J⟩ := (checkedCompact_iff H m ds.length F).mpr S
    have V := checkedCompact_valid H m ds.length F rows J
    obtain ⟨Perm,_,_⟩ := V
    have ⟨Left,Right⟩ := checkedCompact_mass H m ds.length F rows J
    have Align (i : Fin (ds.length+1)) : F i≤runMass (rows i) := by
      cases i using Fin.lastCases with
      | last =>
        rw [Right]
        exact Nat.le_sub_of_add_le (Nat.add_le_add_left Budget _)
      | cast i => exact (Left i).symm.le
    have M := quotas_ofFn F rows Align
    rw [show List.ofFn F=d::ds from of_profileOf _] at M
    refine ⟨List.ofFn rows,by simp [suffixRuns,F,J],⟨M,?_,?_,?_⟩⟩
    · intro r U
      have K : r∈(List.ofFn (expandGroups rows)).flatten := by
        simpa [realized,List.map_ofFn,expandGroups,Function.comp_def] using U
      have K' := (BurningOrdinary.mem_stream H ∅ 0 m r).mp (Perm.mem_iff.mp K)
      exact ⟨by simpa using K'.2.1,K'.2.2.1⟩
    · have N := Perm.nodup_iff.mpr (BurningOrdinary.stream_nodup H ∅ 0 m)
      simpa [realized,List.map_ofFn,expandGroups,Function.comp_def] using N
    · intro rs RS r Rr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp RS
      have Sc := (compactScope_iff H m ds.length n F).mpr S
      have W : (if compactScope H m ds.length n F then oddCompact H m ds.length n F else none)
          = some rows := J
      rw [if_pos Sc] at W
      unfold oddCompact at W
      exact CompactCheck.exactCompact_positive _ _ _ _ _ _ _ W i r Rr

#print axioms middleRuns_build
#print axioms suffixRuns_build
end BurningVerified.FastRecovery
