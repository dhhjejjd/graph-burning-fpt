import ThinAllocation

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
variable {h c q m : ℕ} (G : Corridors (Fin h) (Fin c))

abbrev Base (G : Corridors (Fin h) (Fin c)) (q : ℕ) := Compact.Base q (dim G)

def coordBox (tag : Tag h c) (x : Linear (Var q (dim G))) : Formula (Var q (dim G)) :=
  match tag with
  | .inl _ => eqF x (.lit 0)
  | .inr e => andF (.le (.lit 1) x) (.le (.add x (.lit 1)) (.lit (G.len e)))

def Positions (m : ℕ) (tag : Fin q→Tag h c) (x r : Fin q→ℤ) : Prop :=
  (∀ i, 0≤x i ∧ 0≤r i ∧ r i+1≤(m:ℤ)) ∧
  (∀ i, match tag i with
    | .inl _ => x i=0
    | .inr e => 1≤x i ∧ x i+1≤(G.len e:ℤ)) ∧
  (∀ i j, i≠j → apart (r i) (r j))

def posF (m : ℕ) (tag : Fin q→Tag h c) : Formula (Var q (dim G)) :=
  let balls := List.finRange q
  andF (allF balls fun i => andF (.le (.lit 0) (X i))
    (andF (.le (.lit 0) (R i)) (.le (.add (R i) (.lit 1)) (.lit m))))
    (andF (allF balls fun i => coordBox G (tag i) (X i))
      (allF balls fun i => allF balls fun j => if i=j then truth else diffF (R i) (R j)))

theorem posF_exact (m : ℕ) (tag : Fin q→Tag h c) (v : Var q (dim G)→ℤ) :
    (posF G m tag).holds v ↔ Positions G m tag (fun i => v (.ball (i,false)))
      (fun i => v (.ball (i,true))) := by
  unfold posF Positions
  have T (i : Fin q) : (coordBox G (tag i) (X i)).holds v ↔
      match tag i with
      | .inl _ => v (.ball (i,false))=0
      | .inr e => 1≤v (.ball (i,false)) ∧ v (.ball (i,false))+1≤(G.len e:ℤ) := by
    cases tag i <;> simp [coordBox,Linear.eval,Formula.holds,X]
  have J (i j : Fin q) :
      (if i=j then truth else diffF (R i) (R j)).holds v ↔
        i≠j → apart (v (.ball (i,true))) (v (.ball (j,true))) := by
    by_cases E:i=j <;> simp [E,Linear.eval,apart]
  simp only [holds_andF,holds_allF,List.mem_finRange,true_implies,T,J,Formula.holds,Linear.eval,X,R]

def Geo (m : ℕ) (tag : Fin q→Tag h c) (x r : Fin q→ℤ) (d : Fin (dim G)→ℤ) : Prop :=
  Positions G m tag x r ∧
  layoutGood G tag (fun i => (x i).toNat) (fun i => (r i).toNat) ∧
  ∀ j, d j=(gap G tag (fun i => (x i).toNat) (fun i => (r i).toNat) j:ℤ)

theorem positions_nat {tag : Fin q→Tag h c} {x r : Fin q→ℤ} (P : Positions G m tag x r) :
    let a := fun i => (x i).toNat
    let b := fun i => (r i).toNat
    (∀ i, (a i:ℤ)=x i ∧ (b i:ℤ)=r i) ∧ (∀ i,b i<m) ∧
      coordsValid G tag a ∧ strictCoord tag a ∧ cleanNat tag a ∧ Function.Injective b := by
  have A (i : Fin q) : ((x i).toNat:ℤ)=x i := Int.toNat_of_nonneg (P.1 i).1
  have B (i : Fin q) : ((r i).toNat:ℤ)=r i := Int.toNat_of_nonneg (P.1 i).2.1
  refine ⟨fun i => ⟨A i,B i⟩,?_,?_,?_,?_,?_⟩
  · intro i
    change (r i).toNat<m
    have S := (P.1 i).2.2
    have T := B i
    omega
  · intro i e I
    change (x i).toNat<G.len e
    have S := P.2.1 i
    rw [I] at S
    have J := S.2
    have T := A i
    omega
  · intro i e I
    change 0<(x i).toNat
    have S := P.2.1 i
    rw [I] at S
    have J := S.1
    have T := A i
    omega
  · intro i e I
    change (x i).toNat=0
    have S := P.2.1 i
    rw [I] at S
    have T := A i
    omega
  · intro i j E
    by_contra N
    have S := (apart_iff_ne _ _).mp (P.2.2 i j N)
    exact S ((B i).symm.trans ((congrArg Int.ofNat E).trans (B j)))

theorem positions_cast {tag : Fin q→Tag h c} {x r : Fin q→ℕ} (R : ∀ i, r i<m)
    (I : Function.Injective r) (H : coordsValid G tag x) (P : strictCoord tag x)
    (C : cleanNat tag x) : Positions G m tag (fun i => x i) (fun i => r i) := by
  refine ⟨fun i => by dsimp only; have A := R i; omega,?_,?_⟩
  · intro i
    cases E : tag i with
    | inl a => simp [C i a E]
    | inr e => have A := H i e E; have B := P i e E; exact ⟨by dsimp only; omega,by dsimp only; omega⟩
  · intro i j N
    exact (apart_iff_ne _ _).mpr (fun E => N (I (Int.ofNat.inj E)))

def geoF (m : ℕ) (tag : Fin q→Tag h c) : Formula (Base G q) :=
  let balls := List.finRange q
  let marks := List.finRange h
  let score := fun i a => Compact.compute (layoutScore G tag i a) (.le (.lit 1))
  andF (Circuit.renameF Sum.inl (posF G m tag)) <|
  andF (allF marks fun a => anyF balls fun i => score i a) <|
  andF (allF balls fun i => anyF marks fun a => score i a)
    (allF (List.finRange (dim G)) fun j => Compact.compute (gapExpr G (layout tag) (edgeAt G j))
      (eqF (.var (.inl (.gap j)))))

theorem geo_sound {tag : Fin q→Tag h c} {w : Base G q→ℤ}
    (H : (geoF G m tag).holds w) : Geo G m tag
      (fun i => w (.inl (.ball (i,false)))) (fun i => w (.inl (.ball (i,true))))
      (fun j => w (.inl (.gap j))) := by
  simp only [geoF,holds_andF,holds_allF,holds_anyF,List.mem_finRange,true_implies,true_and,
    Circuit.renameF_exact,posF_exact,Compact.compute,Formula.holds,Linear.eval,holds_eqF] at H
  obtain ⟨P,A,B,C⟩ := H
  let x := fun i => (w (.inl (.ball (i,false)))).toNat
  let r := fun i => (w (.inl (.ball (i,true)))).toNat
  have N (i : Key q) : w (Compact.input i)=((layoutVal x r i):ℤ) := by
    obtain ⟨i,b⟩ := i
    cases b
    · exact (Int.toNat_of_nonneg (P.1 i).1).symm
    · exact (Int.toNat_of_nonneg (P.1 i).2.1).symm
  have E (e : Expr (Key q)) (F : (Circuit.constraints Compact.input Sum.inr e).holds w) :
      w (.inr e)=(e.eval (layoutVal x r):ℤ) := Circuit.sound _ _ w N e F
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro a
    obtain ⟨i,F,T⟩ := A a
    refine ⟨i,?_⟩
    have J := E _ F
    change 0<(layoutScore G tag i a).eval (layoutVal x r)
    omega
  · intro i
    obtain ⟨a,F,T⟩ := B i
    refine ⟨a,?_⟩
    have J := E _ F
    change 0<(layoutScore G tag i a).eval (layoutVal x r)
    omega
  · intro j
    obtain ⟨F,T⟩ := C j
    exact T.trans (E _ F)

theorem geo_complete {tag : Fin q→Tag h c} {v : Var q (dim G)→ℤ}
    (H : Geo G m tag (fun i => v (.ball (i,false))) (fun i => v (.ball (i,true)))
      (fun j => v (.gap j))) : (geoF G m tag).holds (Compact.assignment v) := by
  obtain ⟨P,⟨A,B⟩,C⟩ := H
  let n : Key q→ℕ := fun i => (v (.ball i)).toNat
  let x := fun i => (v (.ball (i,false))).toNat
  let r := fun i => (v (.ball (i,true))).toNat
  have EE : n=layoutVal x r := by funext ⟨i,b⟩; cases b <;> rfl
  have N (i) : (Compact.assignment v) (Compact.input i)=(n i:ℤ) := by
    obtain ⟨i,b⟩ := i
    cases b
    · exact (Int.toNat_of_nonneg (P.1 i).1).symm
    · exact (Int.toNat_of_nonneg (P.1 i).2.1).symm
  have E (e : Expr (Key q)) := Circuit.complete Compact.input Sum.inr (Compact.assignment v) N
    (fun _ => rfl) e
  simp only [geoF,holds_andF,holds_allF,holds_anyF,List.mem_finRange,true_implies,true_and,
    Circuit.renameF_exact,posF_exact,Compact.compute,Formula.holds,Linear.eval,holds_eqF]
  refine ⟨P,?_,?_,?_⟩
  · intro a
    obtain ⟨i,I⟩ := A a
    refine ⟨i,E _,?_⟩
    change 1≤((layoutScore G tag i a).eval n:ℤ)
    rw [EE]
    change 0 < (layoutScore G tag i a).eval (layoutVal x r) at I
    exact_mod_cast (Nat.succ_le_of_lt I)
  · intro i
    obtain ⟨a,I⟩ := B i
    refine ⟨a,E _,?_⟩
    change 1≤((layoutScore G tag i a).eval n:ℤ)
    rw [EE]
    change 0 < (layoutScore G tag i a).eval (layoutVal x r) at I
    exact_mod_cast (Nat.succ_le_of_lt I)
  · intro j
    refine ⟨E _,?_⟩
    change v (.gap j)=((gapExpr G (layout tag) (edgeAt G j)).eval n:ℤ)
    rw [EE]
    exact C j

def bound (m : ℕ) : Base G q→ℕ
  | .inl _ => RawBox G m
  | .inr e => Circuit.radius (fun _ => RawBox G m) e

theorem assignment_box {v : Var q (dim G)→ℤ}
    (H : Guarded.boxed (fun _ => RawBox G m) v) :
    Guarded.boxed (bound G m) (Compact.assignment v) := by
  intro i
  cases i with
  | inl a => exact H a
  | inr e =>
    have P (i : Key q) : (v (.ball i)).toNat ≤ RawBox G m := by
      have K := (H (.ball i)).2
      change v (.ball i) ≤ (RawBox G m:ℤ) at K
      omega
    have E := Circuit.radius_ok (fun _ => RawBox G m) P e
    simp only [bound,Compact.assignment]
    change -(Circuit.radius (fun _ => RawBox G m) e:ℤ) ≤
      (e.eval (fun i => (v (.ball i)).toNat):ℤ) ∧
      (e.eval (fun i => (v (.ball i)).toNat):ℤ) ≤ (Circuit.radius (fun _ => RawBox G m) e:ℤ)
    omega

#print axioms geo_sound
#print axioms geo_complete
end BurningVerified.Symbolic.Thin
