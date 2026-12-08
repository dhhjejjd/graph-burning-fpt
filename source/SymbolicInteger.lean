import SymbolicLayout
import AffineSplit

namespace BurningVerified.Symbolic
open Corridors CapacityList
open scoped BigOperators
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

def integerVal (x r : Fin q → ℤ) : Key q → ℤ :=
  fun (i,b) => if b then r i else x i

/-- All geometry variables are integer variables. Absent paths do not
    occur in the generated pieces, and cover uses a positive witness score. -/
def IntegerLayout (m : ℕ) (tag : Fin q → Tag h c) (x r : Fin q → ℤ) (d : Fin c → ℤ) : Prop :=
  (∀ i, 0≤x i ∧ 0≤r i ∧ r i+1≤(m:ℤ)) ∧
  (∀ i e, tag i = .inr e → x i+1≤(G.len e:ℤ)) ∧
  (∀ i j, i≠j → apart (r i) (r j)) ∧
  (∀ a, ∃ i, ∃ k : ℤ, 1≤k ∧ graph (integerVal x r) (layoutScore G tag i a).compile k) ∧
  (∀ i, ∃ a, ∃ k : ℤ, 1≤k ∧ graph (integerVal x r) (layoutScore G tag i a).compile k) ∧
  (∀ e, graph (integerVal x r) (gapExpr G (layout tag) e).compile (d e))

def gapVal (tag : Fin q → Tag h c) (x r : Fin q → ℕ) (e : Fin c) : ℕ :=
  (gapExpr G (layout tag) e).eval (layoutVal x r)

theorem integer_layout_cast (tag : Fin q → Tag h c) (x r : Fin q → ℕ) (d : Fin c → ℤ) :
    IntegerLayout G m tag (fun i => x i) (fun i => r i) d ↔
      (∀ i, r i<m) ∧ coordsValid G tag x ∧ Function.Injective r ∧
      layoutGood G tag x r ∧ (∀ e, d e=(gapVal G tag x r e:ℤ)) := by
  have V : integerVal (fun i => (x i:ℤ)) (fun i => (r i:ℤ)) =
      fun i => (layoutVal x r i : ℤ) := by
    funext ⟨i,b⟩; cases b <;> rfl
  simp only [IntegerLayout,V,compile_exact]
  have Bound : (∀ i, 0≤(x i:ℤ) ∧ 0≤(r i:ℤ) ∧ (r i:ℤ)+1≤(m:ℤ)) ↔ ∀ i, r i<m := by
    constructor
    · intro H i; have E := (H i).2.2; omega
    · intro H i; have E := H i; omega
  have C : (∀ i e, tag i = .inr e → (x i:ℤ)+1≤(G.len e:ℤ)) ↔ coordsValid G tag x := by
    constructor
    · intro H i e E; have J := H i e E; omega
    · intro H i e E; have J := H i e E; omega
  have Distinct : (∀ i j, i≠j → apart (r i:ℤ) (r j:ℤ)) ↔ Function.Injective r := by
    simp only [apart_iff_ne,ne_eq,Int.natCast_inj]
    exact ⟨fun H _ _ E => Classical.byContradiction (fun N => H _ _ N E),
      fun H _ _ N E => N (H E)⟩
  have Pos (a : ℕ) : (∃ k : ℤ, 1≤k ∧ k=(a:ℤ)) ↔ 0<a := by
    constructor
    · rintro ⟨k,J,rfl⟩; omega
    · intro H; exact ⟨a,by omega,rfl⟩
  simp only [Bound,C,Distinct,Pos,layoutGood,gapVal,and_assoc]

theorem int_layout_to_nat {tag : Fin q → Tag h c} {x r : Fin q → ℤ} {d : Fin c → ℤ}
    (H : IntegerLayout G m tag x r d) :
    let u := fun i => (x i).toNat
    let s := fun i => (r i).toNat
    (∀ i, (u i:ℤ)=x i ∧ (s i:ℤ)=r i) ∧
    (∀ i, s i<m) ∧ coordsValid G tag u ∧ Function.Injective s ∧
    layoutGood G tag u s ∧ (∀ e, d e=(gapVal G tag u s e:ℤ)) := by
  have X (i : Fin q) : ((x i).toNat:ℤ)=x i := Int.toNat_of_nonneg (H.1 i).1
  have R (i : Fin q) : ((r i).toNat:ℤ)=r i := Int.toNat_of_nonneg (H.1 i).2.1
  refine ⟨fun i => ⟨X i,R i⟩, (integer_layout_cast G tag _ _ d).mp ?_⟩
  rwa [show (fun i => ((x i).toNat:ℤ))=x from funext X,
    show (fun i => ((r i).toNat:ℤ))=r from funext R]

theorem reserved_mass {r : Fin q → ℕ} (R : ∀ i, r i<m) (I : Function.Injective r) :
    (mass (reserved R):ℤ) = ∑ i, (2*(r i:ℤ)+1) := by
  have E : Function.Injective (radiusAt R) := fun a b H => I (congrArg Fin.val H)
  unfold mass reserved
  rw [Finset.sum_image (fun _ _ _ _ H => E H)]
  push_cast
  rfl

def LinearSpecial (r : Fin q → ℤ) (ys : RawGroups) : Prop :=
  ys.flatten.Pairwise (fun x y => x = -1 ∨ y = -1 ∨ apart x y) ∧
    ∀ x∈ys.flatten, ∀ i, apart x (r i)

theorem linear_special_iff {r : Fin q → ℕ} (R : ∀ i, r i<m) (ys : RawGroups) :
    LinearSpecial (fun i => (r i:ℤ)) ys ↔ LinearGlobal (reserved R) ys := by
  unfold LinearSpecial LinearGlobal
  constructor
  · rintro ⟨P,W⟩
    refine ⟨P,?_⟩
    intro x H a A
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp A
    exact W x H i
  · rintro ⟨P,W⟩
    exact ⟨P,fun x H i => W x H (radiusAt R i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩

/-- Certified affine splitting on a list whose entries are already integers. -/
def ProfileZ {p} (P : Policy p) (Q : ℕ) (ds : List ℤ) (k : ℕ) : Prop :=
  k≤ds.length ∧
  (∀ i < k, ∀ d, ds[i]? = some d → d+1 ≤ (P.cut (P.atIndex Q i):ℤ)) ∧
  (∀ d, ds[k]? = some d → (P.cut (P.atIndex Q k):ℤ) ≤ d)

theorem profileZ_iff {p} (P : Policy p) (Q : ℕ) (ds : List ℕ) (k : ℕ) :
    ProfileZ P Q (ds.map Int.ofNat) k ↔ ProfileTests P Q ds k := by
  simp only [ProfileZ,ProfileTests,List.length_map,List.getElem?_map]
  constructor
  · rintro ⟨A,B,C⟩
    refine ⟨A,?_,?_⟩
    · intro i hi d D
      have H := B i hi (d:ℤ) (by simp [D])
      omega
    · intro d D
      have H := C (d:ℤ) (by simp [D])
      omega
  · rintro ⟨A,B,C⟩
    refine ⟨A,?_,?_⟩
    · intro i H d D
      cases O : ds[i]? with
      | none => simp [O] at D
      | some n =>
        have R := B i H n O
        simp [O] at D
        omega
    · intro d D
      cases O : ds[k]? with
      | none => simp [O] at D
      | some n =>
        have R := C n O
        simp [O] at D
        omega

inductive RowsZ (m : ℕ) : List ℤ → List ℕ → AffineGroups → Prop
  | nil (ds) : RowsZ m ds [] []
  | cons {d : ℤ} {cap : ℕ} {ds caps xs xss}
      (count : xs.length=cap) (rows : ∀ r∈xs, AffineRow m r)
      (covers : d ≤ (xs.map Prod.snd).sum)
      (rest : RowsZ m ds caps xss) : RowsZ m (d::ds) (cap::caps) (xs::xss)

theorem RowsZ.nil_vals {ds : List ℤ} {xs : AffineGroups} (H : RowsZ m ds [] xs) : xs=[] := by
  cases H
  rfl

theorem rowsZ_iff (ds : List ℕ) (caps : List ℕ) (xs : AffineGroups) :
    RowsZ m (ds.map Int.ofNat) caps xs ↔ AffineChecks m ds caps xs := by
  induction caps generalizing ds xs with
  | nil =>
    constructor
    · intro H; rw [H.nil_vals]; exact .nil _
    · intro H; cases H; exact .nil _
  | cons cap caps ih =>
    cases ds with
    | nil =>
      constructor
      · intro H; cases H
      · intro H; cases H
    | cons d ds =>
      simp only [List.map_cons]
      constructor
      · intro H
        cases H with
        | cons A B C D => exact .cons A B C ((ih _ _).mp D)
      · intro H
        cases H with
        | cons A B C D => exact .cons A B C ((ih _ _).mpr D)

#print axioms integer_layout_cast
#print axioms reserved_mass
#print axioms rowsZ_iff
end BurningVerified.Symbolic
