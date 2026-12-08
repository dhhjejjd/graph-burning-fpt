import SparseSystems

namespace BurningVerified.Symbolic
open Corridors CapacityList
open scoped BigOperators
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

/-- Marked homes carry no meaningful coordinate. Canonicalizing this part
    does not remove any actual geometric solution. -/
def cleanNat (tag : Fin q → Tag h c) (x : Fin q → ℕ) : Prop :=
  ∀ i a, tag i = .inl a → x i=0

def NormalSymbolic (m : ℕ) : Prop :=
  ∃ q≤h, ∃ (tag : Fin q → Tag h c) (x r : Fin q → ℕ),
    cleanNat tag x ∧ coordsValid G tag x ∧
    ∃ R : ∀ i, r i<m, Function.Injective r ∧ layoutGood G tag x r ∧
      Corridors.affineFeasible (reserved R) (List.ofFn (gapVal G tag x r))

theorem normal_symbolic (default : G.Home) (N : SymbolicFeasible G m) : NormalSymbolic G m := by
  classical
  obtain ⟨B,S,F,A⟩ := (symbolic_feasible_iff G default).mp N
  let j := S.equivFin.symm
  let U : Fin S.card → G.Home := fun i => B (j i).val
  let tag := fun i => homeTag G (U i)
  let x := fun i => homeCoord G (U i)
  let r := fun i => (j i).val.val
  have C : cleanNat tag x := by
    intro i a E
    change homeTag G (U i) = .inl a at E
    change homeCoord G (U i)=0
    cases I : U i with
    | mark => rfl
    | inside e k K => simp [I,homeTag] at E
  have H : coordsValid G tag x := fun i => (interpret_original G (U i)).choose
  have BS0 (i : Fin S.card) : homeAt G H i = U i :=
    (interpret_original G (U i)).choose_spec
  have R : ∀ i, r i<m := fun i => (j i).val.isLt
  have I : Function.Injective r := fun a b E => j.injective (Subtype.ext (Fin.ext E))
  have BS (i : Fin S.card) : B (radiusAt R i) = homeAt G H i := (BS0 i).symm
  have RS : reserved R = S := by
    ext y
    simp only [reserved,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact (j i).property
    · intro Y
      refine ⟨S.equivFin ⟨y,Y⟩,?_⟩
      exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,Y⟩)
  refine ⟨S.card,F.1,tag,x,r,C,H,R,I,(layout_good_iff G H R I F.1 B BS).mpr ?_,?_⟩
  · rwa [RS]
  · unfold gapVal
    rwa [layout_gaps G H R B BS,RS]

def cleanInt (tag : Fin q → Tag h c) (x : Fin q → ℤ) : Prop :=
  ∀ i a, tag i = .inl a → x i=0

def RawBox (m : ℕ) : ℕ := 2*m + 1 + ∑ e : Fin c, G.len e

theorem le_rawbox (m : ℕ) (e : Fin c) : G.len e ≤ RawBox G m := by
  have L : G.len e ≤ ∑ i : Fin c, G.len i :=
    Finset.single_le_sum (f:=fun i => G.len i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  unfold RawBox
  omega

theorem rawbox_nonneg (m : ℕ) : 0≤(RawBox G m:ℤ) := Int.natCast_nonneg _

theorem rowsZ_row {m : ℕ} {ds : List ℤ} {caps : List ℕ} {xs : AffineGroups}
    (H : RowsZ m ds caps xs) {row : List (ℤ×ℤ)} (R : row ∈ xs)
    {v : ℤ×ℤ} (V : v∈row) : AffineRow m v := by
  induction H with
  | nil => simp at R
  | cons count rows cov rest ih =>
    rcases List.mem_cons.mp R with rfl|R
    · exact rows _ V
    · exact ih R

theorem fill_bounds {m : ℕ} {ds : List ℤ} {caps : List ℕ} {xs : AffineGroups}
    (H : RowsZ m ds caps xs) (j i : ℕ) : AffineRow m (fill xs (-1,0) j i) := by
  unfold fill
  cases A : xs[j]? with
  | none => simp [A,AffineRow]
  | some row =>
    cases B : row[i]? with
    | none => simp [A,B,AffineRow]
    | some p =>
      have P := rowsZ_row H (List.mem_of_getElem? A) (List.mem_of_getElem? B)
      simpa [A,B] using P

theorem gapVal_bound (tag : Fin q → Tag h c) (x r : Fin q → ℕ) (e : Fin c) :
    gapVal G tag x r e ≤ G.len e := by
  simp only [gapVal,gapExpr,Expr.eval]
  omega

theorem valuation_bounded {tag : Fin q → Tag h c} {x r : Fin q → ℤ} {d : Fin c → ℤ}
    {xs : AffineGroups} {order : List (Fin c)} {k : ℕ}
    (H : BranchOK G m tag order k x r d xs) (C : cleanInt tag x) (v : Var q c) :
    -(RawBox G m:ℤ) ≤ valuation x r d xs v ∧ valuation x r d xs v ≤ (RawBox G m:ℤ) := by
  have M : (2*m+1:ℤ) ≤ RawBox G m := by
    unfold RawBox
    omega
  cases v with
  | ball pair =>
    obtain ⟨i,b⟩ := pair
    cases b
    · have X := (H.1.1 i).1
      change _ ≤ x i ∧ x i ≤ _
      cases T : tag i with
      | inl a => have E := C i a T; omega
      | inr e =>
        have E := H.1.2.1 i e T
        have B := le_rawbox G m e
        omega
    · obtain ⟨_,A,B⟩ := H.1.1 i
      change _ ≤ r i ∧ r i ≤ _
      omega
  | gap e =>
    obtain ⟨_,_,_,_,_,D⟩ := int_layout_to_nat G H.1
    have F := gapVal_bound G tag (fun i => (x i).toNat) (fun i => (r i).toNat) e
    have J := D e
    have B := le_rawbox G m e
    change _ ≤ d e ∧ d e ≤ _
    omega
  | slot j i b =>
    have A := fill_bounds H.2.2.2.1 j i
    unfold AffineRow at A
    cases b <;> simp only [valuation, Bool.false_eq_true,if_false,if_true] <;> omega

theorem normal_branch_of_symbolic (N : NormalSymbolic G m) :
    ∃ q≤h, ∃ (tag : Fin q → Tag h c) (order : List (Fin c)) (k : ℕ), k≤c ∧
      order.Perm (List.finRange c) ∧ ∃ x r d xs,
      cleanInt tag x ∧ BranchOK G m tag order k x r d xs := by
  rcases N with ⟨q,Q,tag,x,r,C,H,R,I,Gd,A⟩
  let g := gapVal G tag x r
  let ds := List.ofFn g
  obtain ⟨order,P,E⟩ := order_exists g
  obtain ⟨k,Prof,xs,Rows,NoDup,Budget⟩ :=
    (affine_split_iff (reserved R) ds).mp ((Corridors.affineFeasible_iff (reserved R) ds).mpr A)
  have N : ds.length=c := List.length_ofFn
  have K : k≤c := Prof.1.trans (by rw [(orderedDemands_perm ds).length_eq,N])
  have CR := card_reserved R I
  have ED : order.map (fun e => (g e:ℤ)) = (orderedDemands ds).map Int.ofNat := by
    rw [← E]
    exact (List.map_map (f:=g) (g:=Int.ofNat)).symm
  refine ⟨q,Q,tag,order,k,K,P,(fun i => x i),(fun i => r i),(fun e => g e),xs,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i a T; simp [C i a T]
  · exact (integer_layout_cast G tag x r _).mpr ⟨R,H,I,Gd,fun _ => rfl⟩
  · rw [ED]; exact pairwise_cast.mpr (orderedDemands_sorted ds)
  · rw [ED]; rw [N,CR] at Prof; exact (profileZ_iff _ _ _ _).mpr Prof
  · rw [ED]; rw [N,CR] at Rows; exact (rowsZ_iff _ _ _).mpr Rows
  · exact (linear_special_iff R _).mpr NoDup
  · rw [ED,← List.map_drop,sum_ofNat,← reserved_mass R I]; exact Budget

#print axioms valuation_bounded
end BurningVerified.Symbolic
