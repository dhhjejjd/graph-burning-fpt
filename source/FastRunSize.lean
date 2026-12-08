import FastRunBuild
import CompactOddSize

namespace BurningVerified.FastRecovery

open BurningBand BurningOrdinary.Batch BurningPartition BurningVerified.CapacityList
open scoped BigOperators

def intervalCount (rs : List (List Run)) : ℕ := (rs.map List.length).sum

theorem encodeSet_length (S : Finset ℕ) : (encodeSet S).length=S.card := by
  simp [encodeSet,singletons]

theorem setRows_count {s : ℕ} (F : Fin s→Finset ℕ) :
    intervalCount (setRows F)=∑ i,(F i).card := by
  simp [intervalCount,setRows,List.map_ofFn,List.sum_ofFn,Function.comp_def,encodeSet_length]

theorem middleRuns_count {m Q : ℕ} {H T : Finset ℕ} {ds : List ℕ} {rows : List (List Run)}
    (E : middleRuns H ds=some (T,rows)) (count : H.card+3*ds.length≤Q)
    (size : ∀ d∈ds,16*(Q+1)≤d ∧ d<m) : intervalCount rows≤3*ds.length := by
  induction ds generalizing H T rows with
  | nil =>
    simp only [middleRuns,Option.some.injEq,Prod.mk.injEq] at E
    simp [← E.2,intervalCount]
  | cons d ds ih =>
    unfold middleRuns at E
    cases X : mediumBin H d with
    | none => rw [X] at E; contradiction
    | some A =>
      obtain ⟨_,Ac,_⟩ := mediumBin_valid (by
        have Z := (size d List.mem_cons_self).1
        omega) (size d List.mem_cons_self).2 X
      rw [X] at E
      dsimp only [Bind.bind,Option.bind] at E
      cases K : middleRuns (H∪A) ds with
      | none => rw [K] at E; contradiction
      | some b =>
        obtain ⟨U,rs⟩ := b
        rw [K] at E
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj E)
        have C := Finset.card_union_le H A
        have S := ih K (by simp only [List.length_cons] at count; omega)
          (fun d J => size d (List.mem_cons_of_mem _ J))
        have W : intervalCount (encodeSet A::rs)=A.card+intervalCount rs := by
          simp only [intervalCount,List.map_cons,List.sum_cons,encodeSet_length]
        rw [W,List.length_cons]
        omega

theorem suffixRuns_count {m : ℕ} {H : Finset ℕ} {ds : List ℕ} {rows : List (List Run)}
    (E : suffixRuns H m ds=some rows) :
    let U := 8192*(ds.length+H.card+2)^2
    intervalCount rows≤U+ds.length*(H.card+U/2+1+ds.length*logCredit (m^2)) := by
  cases ds with
  | nil =>
    have W := Option.some.inj E
    subst rows
    exact Nat.zero_le _
  | cons d ds =>
    let F := profileOf (d::ds)
    change (checkedCompact H m ds.length F).map List.ofFn=some rows at E
    cases K : checkedCompact H m ds.length F with
    | none => rw [K] at E; contradiction
    | some B =>
      rw [K] at E
      obtain rfl := Option.some.inj E
      have A := CompactSize.generated_count_polynomial H m ds.length F B K
      let U := 8192*(ds.length+1+H.card+2)^2
      let V := 8192*(ds.length+H.card+2)^2
      have G : V≤U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have J := Nat.div_le_div_right (c:=2) G
      let C := ds.length+1
      change (∑ i,(B i).length)≤V+C*(H.card+V/2+1+C*logCredit (m^2)) at A
      change intervalCount (List.ofFn B) ≤ U+C*(H.card+U/2+1+C*logCredit (m^2))
      rw [intervalCount,List.map_ofFn,List.sum_ofFn]
      exact A.trans (Nat.add_le_add G (Nat.mul_le_mul_left _ (by omega)))

#print axioms setRows_count
#print axioms middleRuns_count
#print axioms suffixRuns_count
end BurningVerified.FastRecovery
