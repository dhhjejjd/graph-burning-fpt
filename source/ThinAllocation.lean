import ThinColumns

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
open scoped BigOperators
variable {p q m : ℕ}

def AllocOK (m : ℕ) (order : List (Fin p)) (k : ℕ)
    (r : Fin q→ℤ) (d : Fin p→ℤ) (xs : AffineGroups) : Prop :=
  let es := order.map d
  es.Pairwise (·≤·) ∧
  ProfileZ (verifiedPolicy (p-1)) q es k ∧
  RowsZ m es (branchCaps m p q k) xs ∧
  LinearSpecial r (radii xs) ∧
  (es.drop k).sum + (∑ i, (2*r i+1)) + charged xs ≤ (m:ℤ)^2

theorem alloc_exact (m : ℕ) (order : List (Fin p)) (k : ℕ) (v : Var q p → ℤ) :
    (Compact.allocF m order k).holds v ↔
      AllocOK m order k (fun i => v (.ball (i,true))) (fun e => v (.gap e))
        ((slots m k).map (List.map (rowEval v))) := by
  let ds := order.map (D (q:=q))
  let xs := slots (q:=q) (c:=p) m k
  have Sh : xs.map List.length = branchCaps m p q k := slotLayout_shape _ _ _
  have Ds : ds.map (Linear.eval v) = order.map (fun e => v (.gap e)) := by
    simp [ds,List.map_map,Function.comp_def,Linear.eval]
  let ys := xs.map (List.map (rowEval v))
  have S : (xs.flatten.map Prod.fst).map (Linear.eval v) = (radii ys).flatten := by
    simp [radii,ys,List.map_map,List.map_flatten,Function.comp_def,rowEval]
  have C : (xs.flatten.map Prod.snd).map (Linear.eval v) = ys.flatten.map Prod.snd := by
    simp [ys,List.map_map,List.map_flatten,Function.comp_def,rowEval]
  have Z : ((List.finRange q).map (fun i =>
      Linear.add (.add (R i) (R i)) (.lit 1))|>.map (Linear.eval v)).sum =
      ∑ i, (2*v (.ball (i,true))+1) := by
    simp [Function.comp_def,Linear.eval,two_mul,← List.ofFn_eq_map, List.sum_ofFn]
  have Order :
      (allF (pairs ds) fun (a,b) => Formula.le a b).holds v ↔
      (ds.map (Linear.eval v)).Pairwise (·≤·) := by
    rw [holds_allF,List.pairwise_map]
    exact pairs_iff ds (fun a b => a.eval v ≤ b.eval v)
  have Glob :
      (globalF R (xs.flatten.map Prod.fst)).holds v ↔
        LinearSpecial (fun i => v (.ball (i,true))) (radii ys) := by
    rw [globalF_exact,S]
    rfl
  have Bud : (budgetF m k ds xs).holds v ↔
      ((ds.map (Linear.eval v)).drop k).sum + (∑ i, (2*v (.ball (i,true))+1)) + charged ys ≤ (m:ℤ)^2 := by
    simp only [budgetF,Formula.holds,Linear.eval, sumLin_eval,Z,C, ← List.map_drop,charged]
  unfold Compact.allocF AllocOK
  change (andF (allF (pairs ds) _) (andF (profileF _ _ ds k)
    (andF (rowsF m ds xs) (andF (globalF R (xs.flatten.map Prod.fst)) (budgetF m k ds xs))))).holds v ↔ _
  simp only [holds_andF,Order,profileF_exact,rowsF_exact,Glob,Bud,Sh,Ds]
  rfl

theorem fit_of_alloc {r : Fin q → ℕ} (R : ∀ i, r i<m) (I : Function.Injective r)
    {g : Fin p → ℕ} {order : List (Fin p)} (P : order.Perm (List.finRange p))
    {k : ℕ} {xs : AffineGroups}
    (H : AllocOK m order k (fun i => r i) (fun e => g e) xs) :
    Fit (reserved R) (List.ofFn g) := by
  let ds := List.ofFn g
  obtain ⟨Sorted,Prof,Rows,NoDup,Budget⟩ := H
  have Es : order.map (fun e => (g e:ℤ)) = (order.map g).map Int.ofNat :=
    (List.map_map (f:=g) (g:=Int.ofNat)).symm
  have E : order.map g=orderedDemands ds := order_exact g P (pairwise_cast.mp (Es ▸ Sorted))
  have N : ds.length=p := List.length_ofFn
  have C := card_reserved R I
  apply (affine_split_iff (reserved R) ds).mpr
  refine ⟨k,?_,xs,?_,?_,?_⟩
  · rw [N,C]
    exact (profileZ_iff _ _ _ _).mp (by rwa [Es,E] at Prof)
  · rw [N,C]
    exact (rowsZ_iff _ _ _).mp (by rwa [Es,E] at Rows)
  · exact (linear_special_iff R _).mp NoDup
  · rwa [Es,E,← List.map_drop,sum_ofNat,← reserved_mass R I] at Budget

theorem alloc_of_fit {r : Fin q→ℕ} (R : ∀ i, r i<m) (I : Function.Injective r)
    {g : Fin p→ℕ} (A : Fit (reserved R) (List.ofFn g)) :
    ∃ order : List (Fin p), ∃ k≤p, ∃ xs, order.Perm (List.finRange p) ∧
      AllocOK m order k (fun i => r i) (fun j => g j) xs := by
  let ds := List.ofFn g
  obtain ⟨order,P,E⟩ := order_exists g
  obtain ⟨k,Prof,xs,Rows,NoDup,Budget⟩ := (affine_split_iff (reserved R) ds).mp A
  have N : ds.length=p := List.length_ofFn
  have K : k≤p := Prof.1.trans (by rw [(orderedDemands_perm ds).length_eq,N])
  have C := card_reserved R I
  have ED : order.map (fun e => (g e:ℤ))=(orderedDemands ds).map Int.ofNat := by
    rw [← E]
    exact (List.map_map (f:=g) (g:=Int.ofNat)).symm
  refine ⟨order,k,K,xs,P,?_,?_,?_,?_,?_⟩
  · rw [ED]; exact pairwise_cast.mpr (orderedDemands_sorted ds)
  · rw [ED]; rw [N,C] at Prof; exact (profileZ_iff _ _ _ _).mpr Prof
  · rw [ED]; rw [N,C] at Rows; exact (rowsZ_iff _ _ _).mpr Rows
  · exact (linear_special_iff R _).mpr NoDup
  · rw [ED,← List.map_drop,sum_ofNat,← reserved_mass R I]; exact Budget

#print axioms alloc_exact
#print axioms fit_of_alloc
#print axioms alloc_of_fit
end BurningVerified.Symbolic.Thin
