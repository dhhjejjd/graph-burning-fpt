import ThreeBandPacking
import LeafBandClosure

open scoped BigOperators
set_option maxHeartbeats 1000000

namespace BurningVerified.Symbolic
open Corridors CapacityList BurningBand

def FeeCondition {m q : ℕ} (r : Fin q→ℕ) (D : ℕ) (a : List ℕ) (remain : ℕ) : Prop :=
  ∃ sig : Fin q→Option ℕ,
    RadiusProfileOK (min m (D/2+a.length+q)) sig r ∧
    ∃ fee, solve m q D (lowBlocked sig) (profileOf a) = some fee ∧
      (fee : ℤ) + ∑ i, (2*(r i : ℤ)+1) + (remain : ℤ) ≤ (m : ℤ)^2

theorem fee_condition_exact {m q : ℕ} {r : Fin q→ℕ}
    (R : ∀ i,r i<m) (I : Function.Injective r) (D : ℕ) (a : List ℕ) (remain : ℕ) :
    FeeCondition (m:=m) r D a remain ↔
      ∃ fee, solve m q D (asNat (reserved R)) (profileOf a) = some fee ∧
        fee + mass (reserved R) + remain ≤ m^2 := by
  have F (fee : ℕ) :
      ((fee : ℤ) + ∑ i, (2*(r i : ℤ)+1) + (remain : ℤ) ≤ (m : ℤ)^2) ↔
        fee + mass (reserved R) + remain ≤ m^2 := by
    rw [← reserved_mass R I]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨sig,B,fee,M,E⟩
    have C := solve_same_blocked (profileOf a) m q D (lowBlocked_agree R sig B)
    exact ⟨fee,C ▸ M,(F fee).mp E⟩
  · rintro ⟨fee,M,E⟩
    obtain ⟨sig,B⟩ := radiusProfile_complete (min m (D/2+a.length+q)) r
    have C := solve_same_blocked (profileOf a) m q D (lowBlocked_agree R sig B)
    exact ⟨sig,B,fee,C.symm ▸ M,(F fee).mpr E⟩

/-- For small horizon all demand values can be guessed. Otherwise only
    the tiny list receives guessed values; medium and tail carry guard
    intervals and share the affine fee row. -/
def FastPackingBranch {m q : ℕ} (r : Fin q→ℕ) (ds : List ℕ) : Prop :=
  let p := ds.length
  if m < tailLimit p q then
    (∀ d∈ds, d≤m^2) ∧ FeeCondition (m:=m) r (m^2) ds 0
  else
    ∃ a b t : List ℕ, (a++b++t).Perm ds ∧
      (∀ d∈a, d<tinyLimit p q) ∧
      (∀ d∈b, tinyLimit p q≤d ∧ d<tailLimit p q) ∧
      (∀ d∈t, tailLimit p q≤d) ∧
      FeeCondition (m:=m) r (tinyLimit p q) a (b.sum+t.sum)

theorem fast_packing_exact {m q : ℕ} {r : Fin q→ℕ}
    (R : ∀ i,r i<m) (I : Function.Injective r) (ds : List ℕ) :
    FastPackingBranch (m:=m) r ds ↔ Fit (reserved R) ds := by
  let S := reserved R
  let p := ds.length
  have C : S.card=q := card_reserved R I
  change (if m < tailLimit p q then
    (∀ d∈ds, d≤m^2) ∧ FeeCondition (m:=m) r (m^2) ds 0
   else ∃ a b t : List ℕ, (a++b++t).Perm ds ∧
      (∀ d∈a, d<tinyLimit p q) ∧
      (∀ d∈b, tinyLimit p q≤d ∧ d<tailLimit p q) ∧
      (∀ d∈t, tailLimit p q≤d) ∧
      FeeCondition (m:=m) r (tinyLimit p q) a (b.sum+t.sum)) ↔ Fit S ds
  by_cases H : m < tailLimit p q
  · rw [if_pos H]
    have cardFit (F : Fit S ds) : ∀ d∈ds, d≤m^2 := by
      intro d D
      have L := List.le_sum_of_mem D
      have W := F.budget
      unfold freeMass at W
      omega
    have local_iff (A : ∀ d∈ds, d≤m^2) :
        FeeCondition (m:=m) r (m^2) ds 0 ↔ Fit S ds := by
      rw [fee_condition_exact R I]
      have F := fit_with_dp (n:=0) S (profileOf ds) (fun i : Fin 0 => Fin.elim0 i)
        C.le (fun i => A _ (List.getElem_mem i.isLt))
        (Q:=S.card+∑ i, (profileOf ds i).sqrt) le_rfl (Or.inl (by omega))
      rw [of_profileOf,List.ofFn_zero,List.append_nil] at F
      simpa using F.symm
    exact ⟨fun ⟨A,E⟩ => (local_iff A).mp E,fun F => ⟨cardFit F,(local_iff (cardFit F)).mpr F⟩⟩
  · rw [if_neg H]
    have horizon := Nat.le_of_not_gt H
    have L (a b t : List ℕ) (P : (a++b++t).Perm ds)
        (A : ∀ d∈a, d<tinyLimit p q)
        (B : ∀ d∈b, tinyLimit p q≤d ∧ d<tailLimit p q)
        (T : ∀ d∈t, tailLimit p q≤d) :
        FeeCondition (m:=m) r (tinyLimit p q) a (b.sum+t.sum) ↔ Fit S ds := by
      have PC := P.length_eq
      simp only [List.length_append] at PC
      rw [fee_condition_exact R I]
      have E := fit_three_band S (profileOf a) b t C.le (by omega : a.length+b.length+t.length≤p)
        horizon (fun i => A _ (List.getElem_mem i.isLt)) B T
      rw [of_profileOf] at E
      have eq : Fit S ds ↔ Fit S (a++b++t) :=
        ⟨fun H => H.permute P.symm,fun H => H.permute P⟩
      rw [eq,E]
      simp only [Nat.add_assoc,S]
    constructor
    · rintro ⟨a,b,t,P,A,B,T,F⟩
      exact (L a b t P A B T).mp F
    · intro F
      let small (x : ℕ) : Bool := decide (x<tinyLimit p q)
      let medium (x : ℕ) : Bool := decide (x<tailLimit p q)
      let a := ds.filter small
      let rest := ds.filter (fun x => !small x)
      let b := rest.filter medium
      let t := rest.filter (fun x => !medium x)
      have P : (a++b++t).Perm ds := by
        rw [List.append_assoc]
        exact ((List.Perm.refl a).append (List.filter_append_perm medium rest)).trans
          (List.filter_append_perm small ds)
      have A : ∀ d∈a, d<tinyLimit p q := by
        intro d D
        simpa [small] using (List.mem_filter.mp D).2
      have B : ∀ d∈b, tinyLimit p q≤d ∧ d<tailLimit p q := by
        intro d D
        have E := List.mem_filter.mp D
        exact ⟨by simpa [small] using (List.mem_filter.mp E.1).2,by simpa [medium] using E.2⟩
      have T : ∀ d∈t, tailLimit p q≤d := by
        intro d D
        simpa [medium] using (List.mem_filter.mp D).2
      exact ⟨a,b,t,P,A,B,T,(L a b t P A B T).mpr F⟩

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

def FastBandAffineFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ tag∈thinLayouts G q, ∃ x r : Fin q→ℕ,
    coordsValid G tag x ∧ strictCoord tag x ∧
    ∃ _R : ∀ i, r i<m, Function.Injective r ∧
    ∃ z : Fin G.longCount→Fin 3→ℕ,
      let edges := fun j => (G.longEquiv.symm j).val
      (∀ j, z j 2 ≤ G.len (edges j)-1) ∧
      (∀ j, Guard.holds (bandVal x r z) (gapRow G (edges j) j)) ∧
      (∃ gs ∈ chooseMenus (geometryMenus G tag edges), AndGuards (bandVal x r z) gs) ∧
      FastPackingBranch (m:=m) r (List.ofFn fun j => z j 2)

theorem fast_band_affine_iff : FastBandAffineFeasible G m ↔ BandAffineFeasible G m := by
  constructor
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,z,B,L,C,P⟩
    have W := (fast_packing_exact R I (List.ofFn fun j => z j 2)).mp P
    exact ⟨q,H,tag,M,x,r,V,X,R,I,z,B,L,C,(packing_branch_exact R I _).mpr W⟩
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,z,B,L,C,P⟩
    have W := (packing_branch_exact R I (List.ofFn fun j => z j 2)).mp P
    exact ⟨q,H,tag,M,x,r,V,X,R,I,z,B,L,C,(fast_packing_exact R I _).mpr W⟩

#print axioms fee_condition_exact
#print axioms fast_packing_exact
#print axioms fast_band_affine_iff
end BurningVerified.Symbolic

namespace BurningVerified.Named
open Symbolic

def RawInput.fastBandAffine (A : RawInput) : Prop :=
  if H : 0<A.names.size then FastBandAffineFeasible (A.compactAuto H).net A.m else True

theorem RawInput.fastBandAffine_exact (A : RawInput) :
    A.fastBandAffine ↔ ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  rw [←A.bandAffine_exact]
  by_cases H : 0<A.names.size
  · simp only [RawInput.fastBandAffine,RawInput.bandAffine,dif_pos H]
    exact fast_band_affine_iff _
  · simp [RawInput.fastBandAffine,RawInput.bandAffine,H]

#print axioms RawInput.fastBandAffine_exact
end BurningVerified.Named
