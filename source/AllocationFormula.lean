import LayoutFormula
import SlotLayout

namespace BurningVerified.Symbolic
open Corridors CapacityList
open scoped BigOperators

variable {ι : Type*}

def profileF {p} (P : Policy p) (Q : ℕ) (ds : List (Linear ι)) (k : ℕ) : Formula ι :=
  match ds,k with
  | [],0 => truth
  | [],_+1 => falsity
  | d::_,0 => .le (.lit (P.cut Q)) d
  | d::ds,k+1 => andF (.le (.add d (.lit 1)) (.lit (P.cut Q)))
      (profileF P (P.next Q) ds k)

theorem profile_cons_zero {p} (P : Policy p) (Q : ℕ) (d : ℤ) (ds : List ℤ) :
    ProfileZ P Q (d::ds) 0 ↔ (P.cut Q:ℤ)≤d := by
  simp [ProfileZ,Policy.atIndex]

theorem profile_cons_succ {p} (P : Policy p) (Q : ℕ) (d : ℤ) (ds : List ℤ) (k : ℕ) :
    ProfileZ P Q (d::ds) (k+1) ↔ d+1≤(P.cut Q:ℤ) ∧ ProfileZ P (P.next Q) ds k := by
  simp only [ProfileZ,List.length_cons,Nat.succ_le_succ_iff,List.getElem?_cons_succ,Policy.atIndex]
  constructor
  · rintro ⟨A,B,C⟩
    refine ⟨B 0 (by omega) d rfl,A,?_ ,C⟩
    exact fun i hi z I => B (i+1) (by omega) z I
  · rintro ⟨J,A,B,C⟩
    refine ⟨A,?_,C⟩
    intro i hi z Z
    cases i with
    | zero => have E : d=z := Option.some.inj Z; simpa [← E,Policy.atIndex] using J
    | succ i => exact B i (by omega) z Z

theorem profileF_exact {p} (P : Policy p) (Q : ℕ) (ds : List (Linear ι)) (k : ℕ) (v : ι → ℤ) :
    (profileF P Q ds k).holds v ↔ ProfileZ P Q (ds.map (Linear.eval v)) k := by
  induction ds generalizing Q k with
  | nil => cases k <;> simp [profileF,ProfileZ]
  | cons d ds ih =>
    cases k with
    | zero => simp [profileF,profile_cons_zero,Formula.holds,Linear.eval]
    | succ k => simp [profileF,profile_cons_succ,Formula.holds,Linear.eval,ih]

def rowF (m : ℕ) (rw : Linear ι × Linear ι) : Formula ι :=
  let (x,w) := rw
  orF (andF (eqF x (.lit (-1))) (eqF w (.lit 0))) <|
    andF (.le (.lit 0) x) <| andF (.le (.add x (.lit 1)) (.lit m))
    (eqF w (.add (.add (.add x x) (.lit 1)) (.lit 0)))

def rowEval (v : ι → ℤ) (p : Linear ι × Linear ι) : ℤ × ℤ := (p.1.eval v,p.2.eval v)

theorem rowF_exact (m : ℕ) (row : Linear ι × Linear ι) (v : ι → ℤ) :
    (rowF m row).holds v ↔ AffineRow m (rowEval v row) := by
  obtain ⟨x,w⟩ := row
  simp [rowF,AffineRow,rowEval,Formula.holds,Linear.eval,two_mul]

def rowsF (m : ℕ) (ds : List (Linear ι)) (rows : List (List (Linear ι × Linear ι))) : Formula ι :=
  match ds,rows with
  | _,[] => truth
  | [],_::_ => falsity
  | d::ds,rw::rows =>
      andF (allF rw (rowF m)) <| andF (.le d (sumLin (rw.map Prod.snd))) (rowsF m ds rows)

theorem rowsF_exact (m : ℕ) (ds : List (Linear ι)) (rows : List (List (Linear ι × Linear ι))) (v : ι → ℤ) :
    (rowsF m ds rows).holds v ↔
      RowsZ m (ds.map (Linear.eval v)) (rows.map List.length) (rows.map (List.map (rowEval v))) := by
  induction rows generalizing ds with
  | nil =>
    cases ds <;> exact ⟨fun _ => .nil _,fun _ => holds_truth _⟩
  | cons rw rows ih =>
    cases ds with
    | nil =>
      constructor
      · intro H; exact False.elim (holds_not_falsity _ H)
      · intro H; cases H
    | cons d ds =>
      simp only [rowsF,holds_andF,holds_allF,rowF_exact,Formula.holds,sumLin_eval,
        List.map_cons,ih]
      have E : List.map (Linear.eval v) (rw.map Prod.snd) = (rw.map (rowEval v)).map Prod.snd := by
        simp [List.map_map,Function.comp_def,rowEval]
      rw [E]
      constructor
      · rintro ⟨A,B,C⟩
        refine .cons (by simp) ?_ B C
        intro a H
        obtain ⟨p,P,rfl⟩ := List.mem_map.mp H
        exact A p P
      · intro H
        cases H with
        | cons Len A B C =>
          exact ⟨fun p P => A _ (List.mem_map_of_mem P),B,C⟩

def globalF {q : ℕ} (rad : Fin q → Linear ι) (xs : List (Linear ι)) : Formula ι :=
  andF (allF (pairs xs) fun (x,y) =>
    orF (eqF x (.lit (-1))) (orF (eqF y (.lit (-1))) (diffF x y)))
  (allF xs fun x => allF (List.finRange q) fun i => diffF x (rad i))

theorem globalF_exact {q : ℕ} (rad : Fin q → Linear ι) (xs : List (Linear ι))
    (v : ι → ℤ) :
    (globalF rad xs).holds v ↔
      (xs.map (Linear.eval v)).Pairwise (fun x y => x = -1 ∨ y = -1 ∨ apart x y) ∧
      ∀ x∈xs.map (Linear.eval v), ∀ i, apart x ((rad i).eval v) := by
  simp only [globalF,holds_andF,holds_allF,holds_orF,holds_eqF,Linear.eval,holds_diffF,
    List.mem_finRange,true_implies,List.pairwise_map,apart,List.forall_mem_map]
  let Rel := fun a b : Linear ι => a.eval v = -1 ∨ b.eval v = -1 ∨
    a.eval v + 1 ≤ b.eval v ∨ b.eval v + 1 ≤ a.eval v
  exact and_congr (pairs_iff xs Rel) Iff.rfl

def slots {q c} (m k : ℕ) : List (List (Linear (Var q c) × Linear (Var q c))) :=
  slotLayout (fun j i => (.var (.slot j i false),.var (.slot j i true))) 0 (branchCaps m c q k)

def budgetF {q c} (m k : ℕ) (ds : List (Linear (Var q c)))
    (xs : List (List (Linear (Var q c) × Linear (Var q c)))) : Formula (Var q c) :=
  let special := (List.finRange q).map fun i => Linear.add (.add (R i) (R i)) (.lit 1)
  .le (.add (.add (sumLin (ds.drop k)) (sumLin special)) (sumLin (xs.flatten.map Prod.snd)))
    (.lit ((m:ℤ)^2))

def affineF {h c q} (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q → Tag h c)
    (order : List (Fin c)) (k : ℕ) : Formula (Var q c) :=
  let ds := order.map D
  let xs := slots (q:=q) (c:=c) m k
  andF (geomF G m tag)
  (andF (allF (pairs ds) fun (a,b) => .le a b)
  (andF (profileF (verifiedPolicy (c-1)) q ds k)
  (andF (rowsF m ds xs)
  (andF (globalF R (xs.flatten.map Prod.fst)) (budgetF m k ds xs)))))

theorem affineF_exact {h c q} (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q → Tag h c)
    (order : List (Fin c)) (k : ℕ) (v : Var q c → ℤ) :
    (affineF G m tag order k).holds v ↔
      BranchOK G m tag order k (fun i => v (.ball (i,false))) (fun i => v (.ball (i,true)))
        (fun e => v (.gap e)) ((slots m k).map (List.map (rowEval v))) := by
  let ds := order.map (D (q:=q))
  let xs := slots (q:=q) (c:=c) m k
  have Sh : xs.map List.length = branchCaps m c q k := slotLayout_shape _ _ _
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
    simp [List.map_map,Function.comp_def,Linear.eval,two_mul,← List.ofFn_eq_map, List.sum_ofFn]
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
  unfold affineF BranchOK
  change (andF (geomF G m tag) (andF (allF (pairs ds) _) (andF (profileF _ _ ds k)
    (andF (rowsF m ds xs) (andF (globalF R (xs.flatten.map Prod.fst)) (budgetF m k ds xs)))))).holds v ↔ _
  simp only [holds_andF,geomF_exact,Order,profileF_exact,rowsF_exact,Glob,Bud,Sh,Ds]
  rfl

def valuation {q c} (x r : Fin q → ℤ) (d : Fin c → ℤ) (xs : AffineGroups) : Var q c → ℤ
  | .ball (i,b) => if b then r i else x i
  | .gap e => d e
  | .slot j i b => if b then (fill xs (-1,0) j i).2 else (fill xs (-1,0) j i).1

theorem valuation_rows {q c m k : ℕ} {xs : AffineGroups}
    (H : xs.map List.length = branchCaps m c q k) (x r : Fin q → ℤ) (d : Fin c → ℤ) :
    ((slots m k).map (List.map (rowEval (valuation x r d xs)))) = xs := by
  unfold slots
  rw [slotLayout_map,← H]
  exact slotLayout_fill xs (-1,0)

theorem affineF_feasible {h c q} (G : Corridors (Fin h) (Fin c)) (m : ℕ) (tag : Fin q → Tag h c)
    (order : List (Fin c)) (k : ℕ) :
    (∃ v, (affineF G m tag order k).holds v) ↔
    ∃ x r d xs, BranchOK G m tag order k x r d xs := by
  constructor
  · rintro ⟨v,H⟩
    exact ⟨_,_,_,_,(affineF_exact G m tag order k v).mp H⟩
  · rintro ⟨x,r,d,xs,B⟩
    let v := valuation x r d xs
    have H : RowsZ m (order.map d) (branchCaps m c q k) xs := B.2.2.2.1
    refine ⟨v,(affineF_exact G m tag order k v).mpr ?_⟩
    rwa [show (slots m k).map (List.map (rowEval v)) = xs from valuation_rows H.shape x r d]

#print axioms affineF_exact
#print axioms affineF_feasible
end BurningVerified.Symbolic
