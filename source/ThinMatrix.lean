import ThinGeometry
import ThinOriginal

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
variable {h c m q : ℕ} (G : Corridors (Fin h) (Fin c))

structure Choice (h c p : ℕ) where
  q : ℕ
  tag : Fin q→Tag h c
  order : List (Fin p)
  cut : ℕ

def choices (G : Corridors (Fin h) (Fin c)) : List (Choice h c (dim G)) :=
  (List.range (h+1)).flatMap fun q =>
    (thinLayouts G q).flatMap fun tag =>
      (List.finRange (dim G)).permutations.flatMap fun order =>
        (List.range (dim G+1)).map fun k => ⟨q,tag,order,k⟩

theorem choices_spec (C : Choice h c (dim G)) :
    C∈choices G ↔ C.q≤h ∧ C.tag∈thinLayouts G C.q ∧
      C.order.Perm (List.finRange (dim G)) ∧ C.cut≤dim G := by
  obtain ⟨q,tag,order,k⟩ := C
  constructor
  · simp only [choices,List.mem_flatMap,List.mem_map]
    rintro ⟨a,A,b,B,d,D,j,J,E⟩
    cases E
    exact ⟨by simp at A; omega,B,List.mem_permutations.mp D,by simp at J; omega⟩
  · simp only [choices,List.mem_flatMap,List.mem_map]
    rintro ⟨A,B,D,J⟩
    exact ⟨q,List.mem_range.mpr (by omega),tag,B,order,List.mem_permutations.mpr D,
      k,List.mem_range.mpr (by omega),rfl⟩

def form (m : ℕ) (C : Choice h c (dim G)) : Formula (Base G C.q) :=
  andF (geoF G m C.tag) (Circuit.renameF Sum.inl (Compact.allocF m C.order C.cut))

def caseRows (m : ℕ) (C : Choice h c (dim G)) : List (SparseRow (Guarded.Var (Base G C.q))) :=
  Guarded.encode (bound G m) (form G m C)

def caseNumbered (m : ℕ) (C : Choice h c (dim G)) : Numbered :=
  toNumbered (caseRows G m C)

def emit (m : ℕ) : List Numbered :=
  (choices G).map (caseNumbered G m)

structure Payload {h c p : ℕ} (C : Choice h c p) where
  x : Fin C.q→ℤ
  r : Fin C.q→ℤ
  d : Fin p→ℤ
  slots : AffineGroups

def Payload.valid {C : Choice h c (dim G)} (D : Payload C) : Prop :=
  Geo G m C.tag D.x D.r D.d ∧ AllocOK m C.order C.cut D.r D.d D.slots

def extract (m : ℕ) (C : Choice h c (dim G)) (v : Var C.q (dim G)→ℤ) : Payload C :=
  ⟨fun i => v (.ball (i,false)),fun i => v (.ball (i,true)),fun j => v (.gap j),
    (slots m C.cut).map (List.map (rowEval v))⟩

theorem form_sound {C : Choice h c (dim G)} {w : Base G C.q→ℤ}
    (H : (form G m C).holds w) : Payload.valid G (m:=m) (extract G m C (w ∘ Sum.inl)) := by
  simp only [form,holds_andF,Circuit.renameF_exact] at H
  exact ⟨geo_sound G H.1,(alloc_exact m C.order C.cut _).mp H.2⟩

def decodeCase (m : ℕ) (C : Choice h c (dim G)) (xs : List ℤ) : Payload C :=
  let w := expandCols (labels (caseRows G m C)) (modelVal xs)
  extract G m C (fun i => w (.inl (.inl i)))

def decode (m j : ℕ) (xs : List ℤ) : Option (Σ C : Choice h c (dim G), Payload C) :=
  match (choices G)[j]? with
  | none => none
  | some C => if check (caseNumbered G m C) xs then some ⟨C,decodeCase G m C xs⟩ else none

theorem decodeCase_valid {C : Choice h c (dim G)} {xs : List ℤ}
    (H : check (caseNumbered G m C) xs=true) :
    Payload.valid G (m:=m) (decodeCase G m C xs) := by
  have P := (check_iff (caseNumbered G m C) xs).mp H
  have Q := (toNumbered_project (caseRows G m C) (modelVal xs)).mp P.2
  exact form_sound G (Guarded.encode_sound Q)

theorem decode_valid {j : ℕ} {xs : List ℤ} {D : Σ C : Choice h c (dim G), Payload C}
    (E : decode G m j xs=some D) :
    (choices G)[j]?=some D.1 ∧ Payload.valid G (m:=m) D.2 := by
  unfold decode at E
  split at E
  · contradiction
  · rename_i C P
    split at E
    · cases E
      exact ⟨P,decodeCase_valid G (by assumption)⟩
    · contradiction

theorem decode_exists_iff {j : ℕ} {xs : List ℤ} :
    (∃ D,decode G m j xs=some D) ↔
    ∃ A, (emit G m)[j]?=some A ∧ check A xs=true := by
  unfold emit decode
  rw [List.getElem?_map]
  cases E : (choices G)[j]? with
  | none => simp
  | some C =>
    by_cases K : check (caseNumbered G m C) xs=true
    · simp [K]
    · simp [K]

theorem valuation_box {C : Choice h c (dim G)} {x r : Fin C.q→ℕ} {xs : AffineGroups}
    (P : Positions G m C.tag (fun i => x i) (fun i => r i))
    (A : AllocOK m C.order C.cut (fun i => r i) (fun j => gap G C.tag x r j) xs) :
    Guarded.boxed (fun _ => RawBox G m)
      (valuation (fun i => x i) (fun i => r i) (fun j => gap G C.tag x r j) xs) := by
  intro v
  have M : (2*m+1:ℤ)≤RawBox G m := by unfold RawBox; omega
  cases v with
  | ball pair =>
    obtain ⟨i,b⟩ := pair
    cases b
    · change -(RawBox G m:ℤ)≤(x i:ℤ) ∧ (x i:ℤ)≤(RawBox G m:ℤ)
      have S := P.2.1 i
      cases E : C.tag i with
      | inl a => rw [E] at S; dsimp only at S; omega
      | inr e =>
        rw [E] at S
        have B := le_rawbox G m e
        dsimp only at S
        omega
    · change -(RawBox G m:ℤ)≤(r i:ℤ) ∧ (r i:ℤ)≤(RawBox G m:ℤ)
      have S := (P.1 i).2.2
      dsimp only at S
      omega
  | gap j =>
    have S := gapVal_bound G C.tag x r (edgeAt G j)
    have B := le_rawbox G m (edgeAt G j)
    change -(RawBox G m:ℤ)≤(gap G C.tag x r j:ℤ) ∧ (gap G C.tag x r j:ℤ)≤(RawBox G m:ℤ)
    change gap G C.tag x r j≤G.len (edgeAt G j) at S
    omega
  | slot j i b =>
    have F := fill_bounds A.2.2.1 j i
    unfold AffineRow at F
    cases b <;> simp only [valuation,Bool.false_eq_true,if_false,if_true] <;> omega

theorem case_complete {C : Choice h c (dim G)} {x r : Fin C.q→ℕ} {xs : AffineGroups}
    (P : Positions G m C.tag (fun i => x i) (fun i => r i))
    (H : layoutGood G C.tag x r)
    (A : AllocOK m C.order C.cut (fun i => r i) (fun j => gap G C.tag x r j) xs) :
    ∃ model, check (caseNumbered G m C) model=true := by
  let d := fun j => (gap G C.tag x r j:ℤ)
  let v := valuation (fun i => (x i:ℤ)) (fun i => (r i:ℤ)) d xs
  have E : (slots m C.cut).map (List.map (rowEval v))=xs :=
    valuation_rows A.2.2.1.shape _ _ _
  have GA : Geo G m C.tag (fun i => (x i:ℤ)) (fun i => (r i:ℤ)) d := by
    exact ⟨P,by simpa using H,fun _ => by simp [d]⟩
  have GF : (geoF G m C.tag).holds (Compact.assignment v) := geo_complete G GA
  have AF : (Compact.allocF m C.order C.cut).holds v :=
    (alloc_exact m C.order C.cut v).mpr (by rw [E]; exact A)
  have F : (form G m C).holds (Compact.assignment v) := by
    refine (holds_andF _ _ _).mpr ⟨GF,?_⟩
    exact (Circuit.renameF_exact _ _ _).mpr AF
  have B := assignment_box G (valuation_box G P A)
  have V := Guarded.encode_complete B F
  exact ⟨_,normalized_model_complete (caseRows G m C) _ V⟩

#print axioms decode_valid
#print axioms case_complete
end BurningVerified.Symbolic.Thin
