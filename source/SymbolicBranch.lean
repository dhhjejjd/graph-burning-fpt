import SymbolicInteger
import OriginalAffine

namespace BurningVerified.Symbolic
open Corridors CapacityList
open scoped BigOperators
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

theorem order_exists (d : Fin c → ℕ) :
    ∃ order : List (Fin c), order.Perm (List.finRange c) ∧
      order.map d = orderedDemands (List.ofFn d) := by
  refine ⟨(List.finRange c).mergeSort (fun a b => decide (d a≤d b)),
    List.mergeSort_perm _ _,?_⟩
  have M := List.map_mergeSort (f:=d) (l:=List.finRange c)
    (r:=fun a b => decide (d a≤d b)) (s:=fun a b => decide (a≤b)) (fun _ _ _ _ => rfl)
  simpa only [orderedDemands,← List.ofFn_eq_map] using M

theorem order_exact (d : Fin c → ℕ) {order : List (Fin c)}
    (P : order.Perm (List.finRange c)) (S : (order.map d).Pairwise (·≤·)) :
    order.map d = orderedDemands (List.ofFn d) := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm) S (orderedDemands_sorted _)
  exact ((P.map d).trans (by simp [← List.ofFn_eq_map])).trans (orderedDemands_perm _).symm

def branchCaps (m c q k : ℕ) : List ℕ :=
  ((verifiedPolicy (c-1)).headCaps q k).map (min m)

def BranchOK (m : ℕ) (tag : Fin q → Tag h c) (order : List (Fin c)) (k : ℕ)
    (x r : Fin q → ℤ) (d : Fin c → ℤ) (xs : AffineGroups) : Prop :=
  let es := order.map d
  IntegerLayout G m tag x r d ∧
  es.Pairwise (·≤·) ∧
  ProfileZ (verifiedPolicy (c-1)) q es k ∧
  RowsZ m es (branchCaps m c q k) xs ∧
  LinearSpecial r (radii xs) ∧
  (es.drop k).sum + (∑ i, (2*r i+1)) + charged xs ≤ (m:ℤ)^2

def BranchFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ (tag : Fin q → Tag h c) (order : List (Fin c)) (k : ℕ), k≤c ∧
    order.Perm (List.finRange c) ∧
      ∃ (x r : Fin q → ℤ) (d : Fin c → ℤ) (xs : AffineGroups),
        BranchOK G m tag order k x r d xs

theorem pairwise_cast {xs : List ℕ} :
    (xs.map Int.ofNat).Pairwise (·≤·) ↔ xs.Pairwise (·≤·) := by
  simp [List.pairwise_map]

theorem sum_ofNat (xs : List ℕ) : (xs.map Int.ofNat).sum = (xs.sum:ℤ) :=
  (Nat.cast_list_sum xs).symm

theorem branch_feasible_iff :
    BranchFeasible G m ↔ SymbolicFeasible G m := by
  constructor
  · rintro ⟨q,Q,tag,order,k,K,P,x,r,d,xs,J,Sorted,Prof,Rows,NoDup,Budget⟩
    obtain ⟨Vals,R,X,I,Gd,D⟩ := int_layout_to_nat G J
    let a := fun i => (x i).toNat
    let b := fun i => (r i).toNat
    let g := gapVal G tag a b
    let ds := List.ofFn g
    have V : r = fun i => (b i:ℤ) := funext fun i => (Vals i).2.symm
    have Es : order.map d = (order.map g).map Int.ofNat := by
      rw [List.map_map]; exact congrArg (fun F => order.map F) (funext D)
    have E : order.map g = orderedDemands ds := order_exact g P (pairwise_cast.mp (Es ▸ Sorted))
    have N : ds.length=c := List.length_ofFn
    have C := card_reserved R I
    refine ⟨q,Q,tag,a,b,X,R,I,Gd,?_⟩
    apply (Corridors.affineFeasible_iff (reserved R) ds).mp
    apply (affine_split_iff (reserved R) ds).mpr
    refine ⟨k,?_,xs,?_,?_,?_⟩
    · rw [N,C]
      exact (profileZ_iff _ _ _ _).mp (by rwa [Es,E] at Prof)
    · rw [N,C]
      exact (rowsZ_iff _ _ _).mp (by rwa [Es,E] at Rows)
    · rw [V] at NoDup
      exact (linear_special_iff R _).mp NoDup
    · rw [Es,E,V] at Budget
      rwa [← List.map_drop, sum_ofNat,← reserved_mass R I] at Budget
  · rintro ⟨q,Q,tag,x,r,H,R,I,Gd,A⟩
    let g := gapVal G tag x r
    let ds := List.ofFn g
    obtain ⟨order,P,E⟩ := order_exists g
    obtain ⟨k,Prof,xs,Rows,NoDup,Budget⟩ :=
      (affine_split_iff (reserved R) ds).mp ((Corridors.affineFeasible_iff (reserved R) ds).mpr A)
    have N : ds.length=c := List.length_ofFn
    have K : k≤c := Prof.1.trans (by rw [(orderedDemands_perm ds).length_eq,N])
    have C := card_reserved R I
    have ED : order.map (fun e => (g e:ℤ)) = (orderedDemands ds).map Int.ofNat := by
      rw [← E]
      exact (List.map_map (f:=g) (g:=Int.ofNat)).symm
    refine ⟨q,Q,tag,order,k,K,P,(fun i => x i),(fun i => r i),(fun e => g e),xs,?_,?_,?_,?_,?_,?_⟩
    · exact (integer_layout_cast G tag x r _).mpr ⟨R,H,I,Gd,fun _ => rfl⟩
    · rw [ED]
      exact pairwise_cast.mpr (orderedDemands_sorted ds)
    · rw [ED]
      rw [N,C] at Prof
      exact (profileZ_iff _ _ _ _).mpr Prof
    · rw [ED]
      rw [N,C] at Rows
      exact (rowsZ_iff _ _ _).mpr Rows
    · exact (linear_special_iff R _).mpr NoDup
    · rw [ED,← List.map_drop,sum_ofNat,← reserved_mass R I]
      exact Budget

theorem corridor_branch_iff (default : G.Home) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔ BranchFeasible G m :=
  (corridor_burning_symbolic_iff G default).trans (branch_feasible_iff G).symm

theorem connected_branch_normal_form {V : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) (conn : A.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ h≤LeafBounds.markBound (LeafBounds.maxLeaves A) ∧
      2*c≤LeafBounds.portBound (LeafBounds.maxLeaves A) ∧
      (∀ a b, C.Edge a b ↔ A.Adj (iso a) (iso b)) ∧
      ∀ m,
        (∃ t≤m, ∃ history, Legal A.Adj t history ∧ ∀ v, Burned A.Adj t history v) ↔
        BranchFeasible C m := by
  obtain ⟨h,c,C,iso,pos,hb,cb,edges,_⟩ := LeafBounds.bounded_corridor_connected A conn
  exact ⟨h,c,C,iso,pos,hb,cb,edges,fun m =>
    (burns_iff_equiv iso edges m).symm.trans (corridor_branch_iff C (.mark ⟨0,pos⟩))⟩

#print axioms branch_feasible_iff
#print axioms connected_branch_normal_form
end BurningVerified.Symbolic
