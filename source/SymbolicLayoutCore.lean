import SymbolicGeometry
import CorridorCapacity
import Mathlib.Data.Fintype.EquivFin

namespace BurningVerified.Symbolic
open Corridors
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev Key (q : ℕ) := Fin q × Bool

def layout (tag : Fin q → Tag h c) : List (BallExpr (ι:=Key q) (h:=h) (c:=c)) :=
  List.ofFn fun i => ⟨tag i,.var (i,false),.var (i,true)⟩

def layoutVal (x r : Fin q → ℕ) : Key q → ℕ :=
  fun (i,b) => if b then r i else x i

def coordsValid (tag : Fin q → Tag h c) (x : Fin q → ℕ) : Prop :=
  ∀ i e, tag i = .inr e → x i < G.len e

theorem layout_valid {tag : Fin q → Tag h c} {x r : Fin q → ℕ} (H : coordsValid G tag x) :
    Valid G (layout tag) (layoutVal x r) := by
  intro b hb e E
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact H i e E

def homeAt {tag : Fin q → Tag h c} {x : Fin q → ℕ}
    (H : coordsValid G tag x) (i : Fin q) : G.Home :=
  interpret G (tag i) (x i) (H i)

theorem mem_layout_sources {tag : Fin q → Tag h c} {x r : Fin q → ℕ}
    (H : coordsValid G tag x) (s : G.Source) :
    s ∈ sources G (layout tag) (layoutVal x r) (layout_valid G H) ↔
    ∃ i, s = ⟨r i,homeAt G H i⟩ := by
  unfold sources
  constructor
  · intro M
    obtain ⟨⟨b,hb⟩,_,rfl⟩ := List.mem_map.mp M
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    let b : BallExpr (ι:=Key q) (h:=h) (c:=c) := ⟨tag i,.var (i,false),.var (i,true)⟩
    have hb : b ∈ layout tag := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨⟨b,hb⟩,by simp,rfl⟩

def radiusAt {r : Fin q → ℕ} (R : ∀ i, r i<m) (i : Fin q) : Fin m := ⟨r i,R i⟩

def reserved {r : Fin q → ℕ} (R : ∀ i, r i<m) : Finset (Fin m) :=
  Finset.univ.image (radiusAt R)

theorem card_reserved {r : Fin q → ℕ} (R : ∀ i, r i<m) (I : Function.Injective r) :
    (reserved R).card = q := by
  unfold reserved
  rw [Finset.card_image_of_injective]
  · simp
  · exact fun a b H => I (congrArg Fin.val H)

theorem gap_respects_membership {xs ys : List G.Source}
    (E : ∀ s, s∈xs ↔ s∈ys) (RX : ∀ s∈xs, s.r<m) (RY : ∀ s∈ys, s.r<m) (e : Fin c) :
    G.gapLength m xs [] e = G.gapLength m ys [] e := by
  have Width (side : Bool) :
      (G.span G.solved m xs [] e side).w = (G.span G.solved m ys [] e side).w := by
    rw [G.span_fold m RX [] e side,G.span_fold m RY [] e side]
    let w := fun s : G.Source => max (G.endWidth s e side) (G.directWidth s e side)
    change xs.foldl (fun n s => max n (w s)) 0 = ys.foldl (fun n s => max n (w s)) 0
    apply Nat.le_antisymm
    · rw [maxFold]
      have H := (maxFold w xs 0 (xs.foldl (fun n s => max n (w s)) 0)).mp (Nat.le_refl _)
      simpa only [E] using H
    · rw [maxFold]
      have H := (maxFold w ys 0 (ys.foldl (fun n s => max n (w s)) 0)).mp (Nat.le_refl _)
      simpa only [E] using H
  simp only [gapLength,Width]

theorem layout_gaps {tag : Fin q → Tag h c} {x r : Fin q → ℕ}
    (H : coordsValid G tag x) (R : ∀ i, r i<m) (B : Fin m → G.Home)
    (Bspec : ∀ i, B (radiusAt R i) = homeAt G H i) :
    List.ofFn (fun e => (gapExpr G (layout tag) e).eval (layoutVal x r)) = List.ofFn (fun e => G.gapLength m (G.specialSources B (reserved R)) [] e) := by
  have E (s : G.Source) :
      s ∈ sources G (layout tag) (layoutVal x r) (layout_valid G H) ↔
      s ∈ G.specialSources B (reserved R) := by
    rw [mem_layout_sources G H]
    simp only [specialSources,List.mem_map,Finset.mem_toList,reserved,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨radiusAt R i,⟨i,rfl⟩,congrArg (fun b => (⟨r i,b⟩ : G.Source)) (Bspec i)⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,by rw [Bspec i]; rfl⟩
  have RX (s : G.Source) (M : s∈sources G (layout tag) (layoutVal x r) (layout_valid G H)) :
      s.r<m := by
    obtain ⟨i,rfl⟩ := (mem_layout_sources G H s).mp M
    exact R i
  congr 1
  funext e
  rw [gapExpr_exact G _ _ (layout_valid G H) m RX]
  exact gap_respects_membership G E RX (G.specialSources_ready B _) e

def layoutScore (tag : Fin q → Tag h c) (i : Fin q) (a : Fin h) : Expr (Key q) :=
  coverExpr G (tag i) (.var (i,false)) (.var (i,true)) a

def layoutGood (tag : Fin q → Tag h c) (x r : Fin q → ℕ) : Prop :=
  (∀ a, ∃ i, 0 < (layoutScore G tag i a).eval (layoutVal x r)) ∧
  (∀ i, ∃ a, 0 < (layoutScore G tag i a).eval (layoutVal x r))


end BurningVerified.Symbolic
