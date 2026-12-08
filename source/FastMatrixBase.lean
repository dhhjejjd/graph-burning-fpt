import FastBandEnd
import ThinColumns
import Mathlib.Data.List.Sort
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList BurningBand

variable {h c q p : ℕ}

def eqLit {ι : Type*} (x : Linear ι) (n : ℤ) : List (Guard ι) :=
  [(x,.lit n),(.lit n,x)]

theorem eqLit_exact {ι : Type*} (x : Linear ι) (n : ℤ) (v : ι→ℤ) :
    AndGuards v (eqLit x n) ↔ x.eval v=n := by
  simp [AndGuards,eqLit,Guard.holds,Linear.eval,le_antisymm_iff]

theorem andAppend {ι : Type*} (v : ι→ℤ) (a b : List (Guard ι)) :
    AndGuards v (a++b) ↔ AndGuards v a ∧ AndGuards v b :=
  List.forall_mem_append

theorem andFlat {α ι : Type*} (v : ι→ℤ) (xs : List α) (f : α→List (Guard ι)) :
    AndGuards v (xs.flatMap f) ↔ ∀ i∈xs, AndGuards v (f i) := by simp only [AndGuards,List.mem_flatMap]; aesop

theorem allFn {n : ℕ} {α : Type*} (f : Fin n→α) (P : α→Prop) :
    (∀ a∈List.ofFn f, P a) ↔ ∀ i, P (f i) := by simp [List.mem_ofFn]

def gapEdges (G : Corridors (Fin h) (Fin c)) (j : Fin (Thin.dim G)) : Fin c :=
  Thin.edgeAt G j

def coordRows (G : Corridors (Fin h) (Fin c)) (tag : Fin q→Tag h c) (i : Fin q) :
    List (Guard (BandVar q p)) :=
  match tag i with
  | .inl _ => [(.lit 0,gx i)]
  | .inr e => [(.lit 1,gx i),(.add (gx i) (.lit 1),.lit (G.len e))]

def radiusRows (m : ℕ) (i : Fin q) : List (Guard (BandVar q p)) :=
  [(.lit 0,gr i),(.add (gr i) (.lit 1),.lit m)]

def widthRows (G : Corridors (Fin h) (Fin c)) (j : Fin (Thin.dim G)) :
    List (Guard (BandVar q (Thin.dim G))) :=
  [(.lit 0,ga j 0),(.lit 0,ga j 1),(.lit 0,ga j 2),
   (ga j 2,.lit (G.len (gapEdges G j)-1 : ℕ)),gapRow G (gapEdges G j) j]

def baseRows (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q→Tag h c) :
    List (Guard (BandVar q (Thin.dim G))) :=
  (List.finRange q).flatMap (coordRows G tag) ++
  (List.finRange q).flatMap (radiusRows m) ++
  (List.finRange (Thin.dim G)).flatMap (widthRows G)

theorem base_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q→Tag h c)
    (x r : Fin q→ℕ) (z : Fin (Thin.dim G)→Fin 3→ℕ) :
    AndGuards (bandVal x r z) (baseRows G m tag) ↔
      coordsValid G tag x ∧ strictCoord tag x ∧ (∀ i, r i<m) ∧
      (∀ j, z j 2 ≤ G.len (gapEdges G j)-1) ∧
      (∀ j, Guard.holds (bandVal x r z) (gapRow G (gapEdges G j) j)) := by
  have C (i : Fin q) :
      AndGuards (bandVal x r z) (coordRows G tag i) ↔
      ∀ e, tag i=.inr e → x i<G.len e ∧ 0<x i := by
    cases E : tag i with
    | inl a => simp [coordRows,E,AndGuards,Guard.holds,gx,Linear.eval,bandVal,layoutVal]
    | inr e =>
      simp [coordRows,E,AndGuards,Guard.holds,gx,Linear.eval,bandVal,layoutVal]
      omega
  have R (i : Fin q) : AndGuards (bandVal x r z) (radiusRows m i) ↔ r i<m := by
    simp [radiusRows,AndGuards,Guard.holds,gr,Linear.eval,bandVal,layoutVal]
    omega
  have W (j : Fin (Thin.dim G)) : AndGuards (bandVal x r z) (widthRows G j) ↔
      z j 2 ≤ G.len (gapEdges G j)-1 ∧
      Guard.holds (bandVal x r z) (gapRow G (gapEdges G j) j) := by
    simp [widthRows,AndGuards]
    change ((0:ℤ)≤(z j 0:ℤ) ∧ 0≤(z j 1:ℤ) ∧ 0≤(z j 2:ℤ) ∧
      (z j 2:ℤ)≤((G.len (gapEdges G j)-1 : ℕ):ℤ) ∧ _) ↔ _
    simp
  simp only [baseRows,andAppend,andFlat,List.mem_finRange,true_implies,C,R,W,
    coordsValid,strictCoord,forall_and]
  tauto

def xNat (v : BandVar q p→ℤ) (i : Fin q) := (v (.inl (i,false))).toNat
def rNat (v : BandVar q p→ℤ) (i : Fin q) := (v (.inl (i,true))).toNat
def zNat (v : BandVar q p→ℤ) (j : Fin p) (k : Fin 3) := (v (.inr (j,k))).toNat

theorem base_nat (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q→Tag h c)
    (v : BandVar q (Thin.dim G)→ℤ) (B : AndGuards v (baseRows G m tag)) :
    bandVal (xNat v) (rNat v) (zNat v)=v := by
  simp only [baseRows,andAppend,andFlat,List.mem_finRange,true_implies] at B
  obtain ⟨⟨C,R⟩,W⟩ := B
  funext i
  cases i with
  | inl k =>
    obtain ⟨i,b⟩ := k
    cases b
    · change (v (.inl (i,false))).toNat = (v (.inl (i,false))) -- coerced
      apply Int.toNat_of_nonneg
      have D := C i
      cases E : tag i <;> simp [coordRows,E,AndGuards,Guard.holds,Linear.eval,gx] at D <;> omega
    · change (v (.inl (i,true))).toNat = v (.inl (i,true))
      apply Int.toNat_of_nonneg
      exact R i (.lit 0,gr i) (by simp [radiusRows])
  | inr k =>
    obtain ⟨j,k⟩ := k
    change (v (.inr (j,k))).toNat = v (.inr (j,k))
    apply Int.toNat_of_nonneg
    fin_cases k <;> exact W j (.lit 0,ga j _) (by simp [widthRows])

def orderRows {p : ℕ} : List (Fin q) → List (Guard (BandVar q p))
  | [] => []
  | i::is => (is.map fun j => (.add (gr i) (.lit 1),gr j)) ++ orderRows is

theorem ordered_exact (r : Fin q→ℕ) (x : Fin q→ℕ) (z : Fin p→Fin 3→ℕ) (is : List (Fin q)) :
    AndGuards (bandVal x r z) (orderRows is) ↔ is.Pairwise (fun i j => r i < r j) := by
  induction is with
  | nil => simp [orderRows,AndGuards]
  | cons i is ih =>
    simp only [orderRows,andAppend,ih,List.pairwise_cons]
    apply and_congr_left'
    simp only [AndGuards,List.forall_mem_map,Guard.holds,Linear.eval,gr,bandVal,layoutVal,if_true]
    exact forall_congr' fun j => imp_congr_right fun _ => by omega

theorem order_inj (r : Fin q→ℕ) {is : List (Fin q)} (P : is.Perm (List.finRange q))
    (S : is.Pairwise (fun i j => r i<r j)) : Function.Injective r := by
  have J : (is.map r).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact S.imp fun E => Nat.ne_of_lt E
  rw [List.nodup_map_iff_inj_on ((List.nodup_finRange _).perm P.symm)] at J
  exact fun i j E => J i (P.mem_iff.mpr (List.mem_finRange i)) j (P.mem_iff.mpr (List.mem_finRange j)) E

def ordered (r : Fin q→ℕ) : List (Fin q) :=
  (List.finRange q).mergeSort fun i j => decide (r i≤r j)

theorem ordered_perm (r : Fin q→ℕ) : (ordered r).Perm (List.finRange q) :=
  List.mergeSort_perm _ _

theorem ordered_sorted (r : Fin q→ℕ) (I : Function.Injective r) :
    (ordered r).Pairwise (fun i j => r i<r j) := by
  have S := List.pairwise_mergeSort
    (le := fun i j : Fin q => decide (r i≤r j))
    (fun a b c => by simp; exact Nat.le_trans)
    (fun a b => by simpa using Nat.le_total (r a) (r b)) (List.finRange q)
  have N := (List.nodup_finRange q).perm (ordered_perm r).symm
  rw [List.nodup_iff_pairwise_ne] at N
  exact (S.and N).imp (fun ⟨L,E⟩ => lt_of_le_of_ne (of_decide_eq_true L) (fun H => E (I H)))

end BurningVerified.Symbolic.FastMatrix
