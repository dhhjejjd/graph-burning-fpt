import BandCompiler

open scoped BigOperators

namespace BurningVerified.Symbolic
open Corridors CapacityList BurningBand

def smallLimit (p q len : ℕ) : ℕ := (2^(findExponent p q+3*len))^2

def BandPackingBranch {m q : ℕ} {r : Fin q→ℕ} (ds : List ℕ) : Prop :=
  let p := ds.length-1
  ∃ (a t : List ℕ), (a++t).Perm ds ∧
    (∀ j∈a, j<smallLimit p q ds.length) ∧
    (t.length ≤ 1 ∨ ∀ j∈t, (2^findExponent p (q+(a.map Nat.sqrt).sum))^2≤j) ∧
    let D := a.max?.getD 0
    ∃ sig : Fin q→Option ℕ, RadiusProfileOK (min m (D/2+a.length+q)) sig r ∧
      ∃ cost, solve m q D (lowBlocked sig) (profileOf a) = some cost ∧
        (cost : ℤ) + (∑ i, (2*(r i : ℤ)+1)) + (t.sum : ℤ) ≤ (m : ℤ)^2

theorem packing_branch_exact {m q : ℕ} {r : Fin q→ℕ} (R : ∀ i,r i<m)
    (I : Function.Injective r) (ds : List ℕ) :
    BandPackingBranch (m:=m) (r:=r) ds ↔ Fit (reserved R) ds := by
  let p := ds.length-1
  have code (a t : List ℕ) (P : (a++t).Perm ds)
      (cut : t.length ≤ 1 ∨ ∀ j∈t, (2^findExponent p (q+(a.map Nat.sqrt).sum))^2≤j)
      (sig : Fin q→Option ℕ) (X : RadiusProfileOK (min m ((a.max?.getD 0)/2+a.length+q)) sig r) :
      Fit (reserved R) (a++t) ↔
        ∃ cost, solve m q (a.max?.getD 0) (lowBlocked sig) (profileOf a) = some cost ∧
          (cost : ℤ) + (∑ i, (2*(r i : ℤ)+1)) + (t.sum : ℤ) ≤ (m : ℤ)^2 := by
    have K : t.length ≤ p+1 := by
      have L := P.length_eq
      simp only [List.length_append] at L
      dsimp [p]
      omega
    have Z : ∀ i, profileOf a i ≤ a.max?.getD 0 := fun i =>
      List.le_max?_getD_of_mem (List.getElem_mem i.isLt)
    rw [← sqrt_profileOf] at cut
    have J : t.length ≤ 1 ∨ ∀ i : Fin t.length,
        (2^findExponent p (q+∑ j, (profileOf a j).sqrt))^2 ≤ profileOf t i :=
      cut.imp id (fun T i => T _ (List.getElem_mem i.isLt))
    have E := profilePackingExact R I (profileOf a) (profileOf t) Z sig X K J
    have T : (∑ i, profileOf t i) = t.sum := by rw [← List.sum_ofFn,of_profileOf]
    rw [of_profileOf,of_profileOf,← Nat.cast_sum,T] at E
    exact E
  constructor
  · rintro ⟨a,t,P,_,cut,sig,X,c,E,B⟩
    exact ((code a t P cut sig X).mpr ⟨c,E,B⟩).permute P
  · intro F
    let es := orderedDemands ds
    have E := orderedDemands_perm ds
    have O := orderedDemands_sorted ds
    have S : es.length ≤ p+1 := by dsimp [p,es]; rw [E.length_eq]; omega
    obtain ⟨a,t,Q,U⟩ : ∃ a t Q, splitBands p q es = (a,t,Q) := by
      rcases z : splitBands p q es with ⟨a,t,Q⟩
      exact ⟨a,t,Q,rfl⟩
    have K := splitBands_spec p q es O S
    rw [U] at K
    obtain ⟨V,Z,cut,cap⟩ := K
    have P : (a++t).Perm ds := V ▸ E
    have cut' : t.length ≤ 1 ∨ ∀ j∈t, (2^findExponent p (q+(a.map Nat.sqrt).sum))^2≤j := by
      rw [← Z]
      exact cut.imp id And.right
    obtain ⟨sig,X⟩ := radiusProfile_complete (min m ((a.max?.getD 0)/2+a.length+q)) r
    have M := (code a t P cut' sig X).mp (F.permute P.symm)
    exact ⟨a,t,P,by simpa [smallLimit,p,es,E.length_eq] using cap,cut',sig,X,M⟩

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

/-- The geometry is a choice of literal conjunctions of affine guards.
    The packing disjunction enumerates only the bounded prefix and low
    special-radius profile. Remaining gap demands and actual radii are
    integer variables; the permutation identifies, not duplicates, gaps. -/
def BandAffineFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ tag∈thinLayouts G q, ∃ x r : Fin q→ℕ,
    coordsValid G tag x ∧ strictCoord tag x ∧
    ∃ _R : ∀ i, r i<m, Function.Injective r ∧
    ∃ z : Fin G.longCount→Fin 3→ℕ,
      let edges := fun j => (G.longEquiv.symm j).val
      (∀ j, z j 2 ≤ G.len (edges j)-1) ∧
      (∀ j, Guard.holds (bandVal x r z) (gapRow G (edges j) j)) ∧
      (∃ gs ∈ chooseMenus (geometryMenus G tag edges), AndGuards (bandVal x r z) gs) ∧
      BandPackingBranch (m:=m) (r:=r) (List.ofFn fun j => z j 2)

theorem band_affine_iff : BandAffineFeasible G m ↔ BandSymbolicFeasible G m := by
  constructor
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,z,B,L,C,P⟩
    have W := (geom_compiler_exact G V (fun j : Fin G.longCount => (G.longEquiv.symm j).val)
      (fun j => z j 2)).mp ⟨z,fun _ => rfl,L,C⟩
    exact ⟨q,H,tag,M,x,r,V,X,R,I,W.1,_,B,W.2,
      (packingDP_exact _ _).mpr ((packing_branch_exact R I _).mp P)⟩
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,U,d,D,A,P⟩
    obtain ⟨z,Z,L,C⟩ := (geom_compiler_exact G V _ d).mpr ⟨U,A⟩
    let edges := fun j : Fin G.longCount => (G.longEquiv.symm j).val
    have J : (fun j => z j 2) = d := funext Z
    refine ⟨q,H,tag,M,x,r,V,X,R,I,z,fun j => (Z j).symm ▸ D j,L,C,?_⟩
    rw [J]
    exact (packing_branch_exact R I _).mpr ((packingDP_exact _ _).mp P)

theorem corridor_burning_band_affine_iff (default : G.Home) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    BandAffineFeasible G m :=
  (corridor_burning_band_iff G default).trans (band_affine_iff G).symm

#print axioms packing_branch_exact
#print axioms band_affine_iff
#print axioms corridor_burning_band_affine_iff
end BurningVerified.Symbolic

namespace BurningVerified.Named
open Symbolic

def RawInput.bandAffine (A : RawInput) : Prop :=
  if H : 0<A.names.size then BandAffineFeasible (A.compactAuto H).net A.m else True

theorem RawInput.bandAffine_exact (A : RawInput) :
    A.bandAffine ↔ ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  rw [←A.bandFeasible_exact]
  by_cases H : 0<A.names.size
  · simp only [RawInput.bandAffine,RawInput.bandFeasible,dif_pos H]
    exact band_affine_iff _
  · simp [RawInput.bandAffine,RawInput.bandFeasible,H]

#print axioms RawInput.bandAffine_exact
end BurningVerified.Named
