import BoxedBranch
import ExpressionCircuit
import GuardedFormula

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
open scoped BigOperators
variable {h c q : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev Base (q c : ℕ) := Sum (Var q c) (Expr (Key q))

def input : Key q → Base q c := fun i => .inl (.ball i)

def boundsF (m : ℕ) (tag : Fin q → Tag h c) : Formula (Var q c) :=
  let balls := List.finRange q
  andF (allF balls fun i => andF (.le (.lit 0) (X i))
      (andF (.le (.lit 0) (R i)) (.le (.add (R i) (.lit 1)) (.lit m))))
  (andF (allF balls (coordF G tag))
    (allF balls fun i => allF balls fun j =>
      if i=j then truth else diffF (R i) (R j)))

def Ranges (m : ℕ) (tag : Fin q → Tag h c) (v : Var q c → ℤ) : Prop :=
  (∀ i, 0≤v (.ball (i,false)) ∧ 0≤v (.ball (i,true)) ∧ v (.ball (i,true))+1≤(m:ℤ)) ∧
  (∀ i e, tag i = .inr e → v (.ball (i,false))+1≤(G.len e:ℤ)) ∧
  (∀ i j, i≠j → apart (v (.ball (i,true))) (v (.ball (j,true))))

theorem boundsF_exact (m : ℕ) (tag : Fin q → Tag h c) (v : Var q c → ℤ) :
    (boundsF G m tag).holds v ↔ Ranges G m tag v := by
  have J (i j : Fin q) :
      (if i=j then truth else diffF (R i) (R j)).holds v ↔
        i≠j → apart (v (.ball (i,true))) (v (.ball (j,true))) := by
    by_cases E:i=j <;> simp [E,Linear.eval,apart]
  simp only [boundsF,holds_andF,holds_allF,Formula.holds,Linear.eval,coordF_exact,
    J,List.mem_finRange,true_implies,Ranges]

theorem inputs_nonneg {m : ℕ} {tag : Fin q → Tag h c} {v : Var q c → ℤ}
    (H : Ranges G m tag v) (i : Key q) : 0≤v (.ball i) := by
  obtain ⟨i,b⟩ := i
  cases b
  · exact (H.1 i).1
  · exact (H.1 i).2.1

def assignment (v : Var q c → ℤ) : Base q c → ℤ
  | .inl i => v i
  | .inr e => e.eval (fun i => (v (.ball i)).toNat)

def bound (m : ℕ) : Base q c → ℕ
  | .inl _ => RawBox G m
  | .inr e => Circuit.radius (fun _ => RawBox G m) e

theorem assignment_box {m : ℕ} {v : Var q c → ℤ}
    (H : Guarded.boxed (fun _ => RawBox G m) v) :
    Guarded.boxed (bound G m) (assignment v) := by
  intro i
  cases i with
  | inl i => exact H i
  | inr e =>
    have P (i : Key q) : (v (.ball i)).toNat ≤ RawBox G m := by
      have K := (H (.ball i)).2
      change v (.ball i) ≤ (RawBox G m:ℤ) at K
      omega
    have E := Circuit.radius_ok (fun _ => RawBox G m) P e
    simp only [bound,assignment]
    change -(Circuit.radius (fun _ => RawBox G m) e:ℤ) ≤
      (e.eval (fun i => (v (.ball i)).toNat):ℤ) ∧
      (e.eval (fun i => (v (.ball i)).toNat):ℤ) ≤ (Circuit.radius (fun _ => RawBox G m) e:ℤ)
    omega

def compute (e : Expr (Key q)) (Use : Linear (Base q c) → Formula (Base q c)) :
    Formula (Base q c) := andF (Circuit.constraints input Sum.inr e) (Use (.var (.inr e)))

def geoF (m : ℕ) (tag : Fin q → Tag h c) : Formula (Base q c) :=
  let balls := List.finRange q
  let marks := List.finRange h
  let corridors := List.finRange c
  let score := fun i a => compute (layoutScore G tag i a) (.le (.lit 1))
  andF (Circuit.renameF Sum.inl (boundsF G m tag)) <|
  andF (allF marks fun a => anyF balls fun i => score i a) <|
  andF (allF balls fun i => anyF marks fun a => score i a)
    (allF corridors fun e => compute (gapExpr G (layout tag) e) (eqF (.var (.inl (.gap e)))))

theorem intLayout_ranges (v : Var q c → ℤ) (m : ℕ) (tag : Fin q → Tag h c)
    (H : IntegerLayout G m tag (fun i => v (.ball (i,false))) (fun i => v (.ball (i,true)))
      (fun e => v (.gap e))) : Ranges G m tag v := ⟨H.1,H.2.1,H.2.2.1⟩

theorem geo_sound {m : ℕ} {tag : Fin q → Tag h c} {w : Base q c → ℤ}
    (H : (geoF G m tag).holds w) :
    IntegerLayout G m tag (fun i => w (.inl (.ball (i,false)))) (fun i => w (.inl (.ball (i,true))))
      (fun e => w (.inl (.gap e))) := by
  simp only [geoF,holds_andF,holds_allF,holds_anyF,List.mem_finRange,true_implies,true_and,
    Circuit.renameF_exact,boundsF_exact,compute,Formula.holds,Linear.eval,holds_eqF] at H
  obtain ⟨A,B,C,D⟩ := H
  let v : Var q c → ℤ := w ∘ Sum.inl
  let n : Key q → ℕ := fun i => (v (.ball i)).toNat
  have N (i : Key q) : w (input i)=(n i:ℤ) := (Int.toNat_of_nonneg (inputs_nonneg G A i)).symm
  have E (e : Expr (Key q)) (F : (Circuit.constraints input Sum.inr e).holds w) :
      graph (fun i => v (.ball i)) e.compile (w (.inr e)) := by
    have Z := Circuit.sound input Sum.inr w N e F
    have V : (fun i => v (.ball i)) = fun i => (n i:ℤ) := funext fun i => N i
    rw [V,compile_exact]
    exact Z
  unfold IntegerLayout
  rw [← val_split (fun a => w (.inl a))]
  refine ⟨A.1,A.2.1,A.2.2,?_,?_,?_⟩
  · intro a
    obtain ⟨i,F,T⟩ := B a
    exact ⟨i,w (.inr _),T,E _ F⟩
  · intro i
    obtain ⟨a,F,T⟩ := C i
    exact ⟨a,w (.inr _),T,E _ F⟩
  · intro e
    obtain ⟨F,T⟩ := D e
    change graph (fun i => v (.ball i)) (gapExpr G (layout tag) e).compile (w (.inl (.gap e)))
    rw [T]
    exact E _ F

theorem geo_complete {m : ℕ} {tag : Fin q → Tag h c} {v : Var q c → ℤ}
    (H : IntegerLayout G m tag (fun i => v (.ball (i,false))) (fun i => v (.ball (i,true)))
      (fun e => v (.gap e))) : (geoF G m tag).holds (assignment v) := by
  have A := intLayout_ranges G v m tag H
  let n : Key q → ℕ := fun i => (v (.ball i)).toNat
  have N (i : Key q) : (assignment v) (input i)=(n i:ℤ) := (Int.toNat_of_nonneg (inputs_nonneg G A i)).symm
  have E (e : Expr (Key q)) : (Circuit.constraints input Sum.inr e).holds (assignment v) :=
    Circuit.complete input Sum.inr _ N (fun _ => rfl) e
  have V : (fun i => v (.ball i)) = fun i => (n i:ℤ) := funext fun i => N i
  unfold IntegerLayout at H
  rw [← val_split v,V] at H
  obtain ⟨_,_,_,B,C,D⟩ := H
  simp only [geoF,holds_andF,holds_allF,holds_anyF,List.mem_finRange,true_implies,true_and,
    Circuit.renameF_exact,boundsF_exact,compute,Formula.holds,Linear.eval,holds_eqF]
  refine ⟨A,?_,?_,?_⟩
  · intro a
    obtain ⟨i,k,T,F⟩ := B a
    rw [compile_exact] at F
    refine ⟨i,E _,?_⟩
    change 1≤(Expr.eval n (layoutScore G tag i a):ℤ)
    rwa [← F]
  · intro i
    obtain ⟨a,k,T,F⟩ := C i
    rw [compile_exact] at F
    refine ⟨a,E _,?_⟩
    change 1≤(Expr.eval n (layoutScore G tag i a):ℤ)
    rwa [← F]
  · intro e
    exact ⟨E _,(compile_exact _ _ _).mp (D e)⟩

def allocF (m : ℕ) (order : List (Fin c)) (k : ℕ) : Formula (Var q c) :=
  let ds := order.map D
  let xs := slots (q:=q) (c:=c) m k
  andF (allF (pairs ds) fun (a,b) => .le a b)
  (andF (profileF (verifiedPolicy (c-1)) q ds k)
  (andF (rowsF m ds xs)
  (andF (globalF R (xs.flatten.map Prod.fst)) (budgetF m k ds xs))))

theorem affine_decomp (m : ℕ) (tag : Fin q → Tag h c) (order : List (Fin c)) (k : ℕ) :
    affineF G m tag order k = andF (geomF G m tag) (allocF (q:=q) m order k) := rfl

def compactF (m : ℕ) (tag : Fin q → Tag h c) (order : List (Fin c)) (k : ℕ) : Formula (Base q c) :=
  andF (geoF G m tag) (Circuit.renameF Sum.inl (allocF (q:=q) m order k))

theorem compact_sound {m : ℕ} {tag : Fin q → Tag h c} {order : List (Fin c)} {k : ℕ}
    {w : Base q c → ℤ} (H : (compactF G m tag order k).holds w) :
    (affineF G m tag order k).holds (w ∘ Sum.inl) := by
  rw [affine_decomp,holds_andF,geomF_exact]
  simp only [compactF,holds_andF,Circuit.renameF_exact] at H
  exact ⟨geo_sound G H.1,H.2⟩

theorem compact_complete {m : ℕ} {tag : Fin q → Tag h c} {order : List (Fin c)} {k : ℕ}
    {v : Var q c → ℤ} (H : (affineF G m tag order k).holds v) :
    (compactF G m tag order k).holds (assignment v) := by
  rw [affine_decomp,holds_andF,geomF_exact] at H
  simp only [compactF,holds_andF,Circuit.renameF_exact]
  exact ⟨geo_complete G H.1,H.2⟩

#print axioms compact_sound
#print axioms compact_complete
end BurningVerified.Symbolic.Compact
