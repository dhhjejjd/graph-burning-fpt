import BandOfferILP
import BandPackingILP
import BandRaw

namespace BurningVerified.Symbolic
open Corridors CapacityList

variable {h c q p m : ℕ} (G : Corridors (Fin h) (Fin c))

def markerMenu (tag : Fin q→Tag h c) (a : Fin h) : List (List (Guard (BandVar q p))) :=
  (List.finRange q).flatMap fun i => markOptions G tag i a

def contactMenu (tag : Fin q→Tag h c) (i : Fin q) : List (List (Guard (BandVar q p))) :=
  (List.finRange h).flatMap fun a => markOptions G tag i a

theorem markerMenu_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ) (a : Fin h) :
    OrGuards (bandVal x r z) (markerMenu G tag a) ↔
      ∃ i, ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i := by
  unfold OrGuards markerMenu
  simp only [List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨g,⟨i,M⟩,H⟩
    exact ⟨i,(markOptions_exact G V z i a).mp ⟨g,M,H⟩⟩
  · rintro ⟨i,H⟩
    obtain ⟨g,M,K⟩ := (markOptions_exact G V z i a).mpr H
    exact ⟨g,⟨i,M⟩,K⟩

theorem contactMenu_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ) (i : Fin q) :
    OrGuards (bandVal x r z) (contactMenu G tag i) ↔
      ∃ a, ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i := by
  unfold OrGuards contactMenu
  simp only [List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨g,⟨a,M⟩,H⟩
    exact ⟨a,(markOptions_exact G V z i a).mp ⟨g,M,H⟩⟩
  · rintro ⟨a,H⟩
    obtain ⟨g,M,K⟩ := (markOptions_exact G V z i a).mpr H
    exact ⟨g,⟨a,M⟩,K⟩

def gapRow (e : Fin c) (j : Fin p) : Guard (BandVar q p) :=
  (.lit (G.len e-1 : ℕ), .add (.add (ga j 2) (ga j 0)) (ga j 1))

def geometryMenus (tag : Fin q→Tag h c) (edges : Fin p→Fin c) :
    List (List (List (Guard (BandVar q p)))) :=
  List.ofFn (markerMenu G tag) ++ List.ofFn (contactMenu G tag) ++
    List.ofFn (fun j => sideMenu G tag (edges j) false j 0) ++
    List.ofFn (fun j => sideMenu G tag (edges j) true j 1)

theorem geometryMenus_count (tag : Fin q→Tag h c) (edges : Fin p→Fin c) :
    (geometryMenus G tag edges).length = h+q+2*p := by
  simp only [geometryMenus,List.length_append,List.length_ofFn]
  omega

theorem gapRow_exact (x r : Fin q→ℕ) (z : Fin p→Fin 3→ℕ) (e : Fin c) (j : Fin p) :
    Guard.holds (bandVal x r z) (gapRow G e j) ↔ G.len e-1 ≤ z j 2+z j 0+z j 1 := by
  change ((G.len e-1 : ℕ) : ℤ) ≤ (z j 2 : ℤ)+(z j 0 : ℤ)+(z j 1 : ℤ) ↔ _
  exact_mod_cast Iff.rfl

theorem geometryMenus_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (z : Fin p→Fin 3→ℕ) (edges : Fin p→Fin c) :
    (∀ menu ∈ geometryMenus G tag edges, OrGuards (bandVal x r z) menu) ↔
      OfferLayoutGood G tag x r ∧ ∀ j,
        (z j 0=0 ∨ ∃ b∈layout tag, OneSide G b (layoutVal x r) (edges j) false (z j 0)) ∧
        (z j 1=0 ∨ ∃ b∈layout tag, OneSide G b (layoutVal x r) (edges j) true (z j 1)) := by
  have A {n : ℕ} (f : Fin n→List (List (Guard (BandVar q p))))
      (P : List (List (Guard (BandVar q p)))→Prop) :
      (∀ x ∈ List.ofFn f, P x) ↔ ∀ i, P (f i) := by
    constructor
    · intro H i; exact H _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro H x M
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp M
      exact H i
  simp only [geometryMenus,List.forall_mem_append]
  rw [A (markerMenu G tag) (OrGuards (bandVal x r z)),
    A (contactMenu G tag) (OrGuards (bandVal x r z)),
    A (fun j => sideMenu G tag (edges j) false j 0) (OrGuards (bandVal x r z)),
    A (fun j => sideMenu G tag (edges j) true j 1) (OrGuards (bandVal x r z))]
  simp only [OfferLayoutGood, markerMenu_exact G V z, contactMenu_exact G V z,
    sideMenu_exact G V z,forall_and]
  tauto

/-- Select one actual conjunction in each menu; no extra variable is
    introduced for its selector. -/
def chooseMenus {ι : Type*} : List (List (List (Guard ι))) → List (List (Guard ι))
  | [] => [[]]
  | m::ms =>
    let rest := chooseMenus ms
    m.flatMap fun g => rest.map (g++·)

theorem chooseMenus_exact {ι : Type*} (v : ι→ℤ) (ms : List (List (List (Guard ι)))) :
    (∃ gs ∈ chooseMenus ms, AndGuards v gs) ↔ ∀ a∈ms, OrGuards v a := by
  induction ms with
  | nil => simp [chooseMenus,AndGuards]
  | cons a as ih =>
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨g,M,H⟩
      obtain ⟨b,B,K⟩ := List.mem_flatMap.mp M
      obtain ⟨r,R,rfl⟩ := List.mem_map.mp K
      unfold AndGuards at H
      simp only [List.forall_mem_append] at H
      exact ⟨⟨b,B,H.1⟩,ih.mp ⟨r,R,H.2⟩⟩
    · rintro ⟨⟨b,B,E⟩,H⟩
      obtain ⟨r,R,F⟩ := ih.mpr H
      refine ⟨b++r,List.mem_flatMap.mpr ⟨b,B,List.mem_map.mpr ⟨r,R,rfl⟩⟩,?_⟩
      exact (List.forall_mem_append).mpr ⟨E,F⟩

theorem geom_compiler_exact {tag : Fin q→Tag h c} {x r : Fin q→ℕ}
    (V : coordsValid G tag x) (edges : Fin p→Fin c) (d : Fin p → ℕ) :
    (∃ z : Fin p→Fin 3→ℕ, (∀ j, z j 2=d j) ∧
      (∀ j, Guard.holds (bandVal x r z) (gapRow G (edges j) j)) ∧
      ∃ gs ∈ chooseMenus (geometryMenus G tag edges), AndGuards (bandVal x r z) gs) ↔
      OfferLayoutGood G tag x r ∧ ∀ j, GapOffer G (layout tag) (layoutVal x r) (edges j) (d j) := by
  constructor
  · rintro ⟨z,D,rows,gs,M,H⟩
    obtain ⟨K,W⟩ := (geometryMenus_exact G V z edges).mp
      ((chooseMenus_exact _ _).mp ⟨gs,M,H⟩)
    exact ⟨K,fun j => ⟨z j 0,z j 1,(W j).1,(W j).2,by
      rw [← D j]; exact (gapRow_exact G x r z (edges j) j).mp (rows j)⟩⟩
  · rintro ⟨K,W⟩
    choose a b Ha Hb H using W
    let z (i : Fin p) (j : Fin 3) := if j=0 then a i else if j=1 then b i else d i
    have Z (j : Fin p) : z j 0=a j ∧ z j 1=b j ∧ z j 2=d j := by simp [z]
    refine ⟨z,fun j => (Z j).2.2,?_,?_⟩
    · intro j
      rw [gapRow_exact,(Z j).1,(Z j).2.1,(Z j).2.2]
      exact H j
    · refine (chooseMenus_exact _ _).mpr ((geometryMenus_exact G V z edges).mpr ⟨K,?_⟩)
      intro j
      rw [(Z j).1,(Z j).2.1]
      exact ⟨Ha j,Hb j⟩

#print axioms geometryMenus_count
#print axioms geometryMenus_exact
#print axioms chooseMenus_exact
#print axioms geom_compiler_exact
end BurningVerified.Symbolic
