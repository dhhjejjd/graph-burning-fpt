import FastRunBuild
import ThreeBandPacking

namespace BurningVerified.FastRecovery
open BurningBand BurningOrdinary.Batch BurningVerified.CapacityList BurningVerified.Corridors
open scoped BigOperators

abbrev Labeled (α : Type*) := List (α × ℕ)
def amounts {α : Type*} (d : Labeled α) : List ℕ := d.map Prod.snd

def divide {α : Type*} (m q : ℕ) (ds : Labeled α) :
     Labeled α × Labeled α × Labeled α :=
  let p := ds.length
  if m<tailLimit p q then (ds,[],[]) else
  let below (e : α × ℕ) := decide (e.2<tinyLimit p q)
  let mid (e : α × ℕ) := decide (e.2<tailLimit p q)
  let rest := ds.filter fun e => !below e
  (ds.filter below, rest.filter mid, rest.filter fun e => !mid e)

def recoverLabeled {α : Type*} (m : ℕ) (S : RSet m) (ds : Labeled α) :
    Option (List α × List (List Run)) :=
  let p := ds.length
  let q := S.card
  let (small,mid,tail) := divide m q ds
  let D := if m<tailLimit p q then m^2 else tinyLimit p q
  (stagedRuns (asNat S) m q D (amounts small) (amounts mid) (amounts tail)).map
    (fun rs => ((small++mid++tail).map Prod.fst,rs))

/-- A fixed feasible demand vector reconstructs all row labels through the
    same stable tier classification used for packing. -/
theorem recoverLabeled_build {α : Type*} {m : ℕ} (S : RSet m) (ds : Labeled α)
    (F : Fit S (amounts ds)) :
    ∃ keys rows,
      keys.Perm ds ∧ Ledger (asNat S) m (amounts keys) rows ∧
      recoverLabeled m S ds=some (keys.map Prod.fst,rows) := by
  let p := ds.length
  let q := S.card
  let H := asNat S
  have HC : H.card=q := by simp [H,q,asNat]
  have R : ∀ r∈H, r<m := by
    intro r M
    obtain ⟨x,_,rfl⟩ := mem_asNat.mp M
    exact x.isLt
  by_cases small : m<tailLimit p q
  · let a := amounts ds
    let D := m^2
    have U (d : ℕ) (J : d∈a) : d≤D := by
      have K : d≤(amounts ds).sum := List.le_sum_of_mem J
      have W := F.budget
      unfold freeMass at W
      dsimp [D]
      omega
    have T (i : Fin a.length) : profileOf a i≤D := U _ (List.getElem_mem i.isLt)
    have FF : Fit S (List.ofFn (profileOf a)) := by rwa [of_profileOf]
    obtain ⟨O,A,J,E⟩ := (indexed_fit_iff _ _).mp FF
    have Ovalid := (NatValid_iff S (profileOf a) O).mpr ⟨A,J,E⟩
    obtain ⟨fee,ok,le⟩ := (solve_bounded HC.le T _).mpr ⟨_,Ovalid,le_rfl⟩
    have B := mass_le (Corridors.unavailable S O)
    have Jj : mass (Corridors.unavailable S O)= mass S+∑ i,mass (O i) :=
      Corridors.unavailable_weight S O A J
    rw [Jj] at B
    simp only [cost,mass_asNat] at le
    have B0 : fee+BurningBand.mass H+([] : List ℕ).sum+([] : List ℕ).sum≤m^2 := by
      change fee+BurningBand.mass (asNat S)+0+0≤_
      rw [mass_asNat]
      omega
    obtain ⟨rows,X,G⟩ := stagedRuns_build (Q:=H.card+(a.map Nat.sqrt).sum)
      (p:=p) (small:=a) (mid:=[]) (tail:=[]) R HC.le U (by simp)
      (by simp) (by simp) (by simp) fee ok B0
    have small' : m<tailLimit ds.length S.card := small
    refine ⟨ds,rows, .refl _,by simpa only [List.append_nil] using G,?_⟩
    simp only [recoverLabeled,divide,if_pos small',amounts,List.map_nil,List.append_nil]
    change (stagedRuns H m q D a [] []).map _=_
    rw [X]
    rfl
  · let test (e : α×ℕ) := decide (e.2<tinyLimit p q)
    let rise (e : α×ℕ) := decide (e.2<tailLimit p q)
    let a := ds.filter test
    let rest := ds.filter (fun x => !test x)
    let b := rest.filter rise
    let t := rest.filter (fun x => !rise x)
    let D := tinyLimit p q
    let Q := tripleHoles p q
    let HZ := (a++b++t)
    have P : HZ.Perm ds := by
      change (a++b++t).Perm ds
      rw [List.append_assoc]
      exact ((List.Perm.refl a).append (List.filter_append_perm rise rest)).trans
        (List.filter_append_perm test ds)
    have Klen : a.length+b.length+t.length≤p := by
      have E := P.length_eq
      simpa [HZ,p,Nat.add_assoc] using E.le
    have XL (d : ℕ) (A : d∈amounts a) : d<D := by
      obtain ⟨e,U,rfl⟩ := List.mem_map.mp A
      simpa [test] using (List.mem_filter.mp U).2
    have ML (d : ℕ) (A : d∈amounts b) : D≤d ∧ d<tailLimit p q := by
      obtain ⟨e,U,rfl⟩ := List.mem_map.mp A
      have E := List.mem_filter.mp U
      exact ⟨by simpa [test,D] using (List.mem_filter.mp E.1).2,by simpa [rise] using E.2⟩
    have TL (d : ℕ) (A : d∈amounts t) : tailLimit p q≤d := by
      obtain ⟨e,U,rfl⟩ := List.mem_map.mp A
      simpa [rise] using (List.mem_filter.mp U).2
    have V : (amounts a++amounts b++amounts t).Perm (amounts ds) := by
      simpa [amounts,HZ,List.map_append] using P.map Prod.snd
    have Len : (amounts a).length+(amounts b).length+(amounts t).length≤p :=
      by simpa [amounts] using Klen
    have Horizon := Nat.le_of_not_gt small
    have K := fit_three_band S (profileOf (amounts a)) (amounts b) (amounts t)
      (q:=q) (p:=p) le_rfl Len Horizon (fun i => XL _ (List.getElem_mem i.isLt)) ML TL
    rw [of_profileOf] at K
    obtain ⟨fee,Fee,B⟩ := K.mp (F.permute V.symm)
    let cap := 64*(p+q+1)
    have W : ((amounts a).map Nat.sqrt).sum≤a.length*cap := by
      rw [←sqrt_profileOf]
      calc
        _ ≤ ∑ _i : Fin (amounts a).length, cap :=
          Finset.sum_le_sum (fun i _ => tiny_sqrt_le (XL _ (List.getElem_mem i.isLt)))
        _ = _ := by
          rw [Finset.sum_const,Nat.nsmul_eq_mul]
          have I : (Finset.univ : Finset (Fin (amounts a).length)).card=a.length := by
            rw [Finset.card_univ,Fintype.card_fin]
            exact List.length_map _
          rw [I]
    have Jc : H.card+((amounts a).map Nat.sqrt).sum+3*(amounts b).length≤Q := by
      have P₁ := Nat.mul_le_mul_right cap (by omega : a.length≤p)
      have P₂ := Nat.mul_le_mul_left 3 (by omega : b.length≤p)
      rw [HC]
      have LB : (amounts b).length=b.length := by simp [amounts]
      rw [LB]
      change q+_+3*b.length≤q+p*(cap+3)
      rw [Nat.mul_add]
      omega
    have Jm (d : ℕ) (M : d∈amounts b) : 16*(Q+1)≤d ∧ d<m :=
      ⟨(tinyLimit_enough p q).trans (ML d M).1,(ML d M).2.trans_le Horizon⟩
    have Jt (d : ℕ) (M : d∈amounts t) : (2^findExponent p Q)^2≤d :=
      (Nat.le_max_right _ _).trans (TL d M)
    have B0 : fee+BurningBand.mass H+(amounts b).sum+(amounts t).sum≤m^2 := by
      simpa only [H,mass_asNat] using B
    obtain ⟨rows,X,G⟩ := stagedRuns_build (Q:=Q) (p:=p) (q:=q) R HC.le
      (fun d M => (XL d M).le) Jc Jm (by omega) Jt fee Fee B0
    have small' : ¬m<tailLimit ds.length S.card := small
    refine ⟨HZ,rows,P,by simpa [amounts,HZ,List.map_append] using G,?_⟩
    simp only [recoverLabeled,divide,if_neg small']
    change ((stagedRuns H m q D (amounts a) (amounts b) (amounts t)).map
      (fun rs => (HZ.map Prod.fst,rs)))=some _
    rw [X]
    rfl

#print axioms recoverLabeled_build
end BurningVerified.FastRecovery
