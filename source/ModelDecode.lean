import CompactIO

namespace BurningVerified.Symbolic.Compact
open Corridors CapacityList
variable {h c : ℕ}

structure Choice (h c : ℕ) where
  q : ℕ
  tag : Fin q → Tag h c
  order : List (Fin c)
  cut : ℕ

def choices (h c : ℕ) : List (Choice h c) :=
  (List.range (h+1)).flatMap fun q =>
    (layouts h c q).flatMap fun tag =>
      (List.finRange c).permutations.flatMap fun order =>
        (List.range (c+1)).map fun k => ⟨q,tag,order,k⟩

def caseRows (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c) :
    List (SparseRow (Guarded.Var (Base C.q c))) :=
  Guarded.encode (bound G m) (compactF G m C.tag C.order C.cut)

def caseNumbered (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c) : Numbered :=
  toNumbered (caseRows G m C)

theorem numbered_has_choices (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    emitNumbered G m = (choices h c).map (caseNumbered G m) := by
  simp [emitNumbered,emit,emitFor,choices,List.map_flatMap,List.map_map,Function.comp_def,caseNumbered,caseRows]

structure Payload {h c : ℕ} (C : Choice h c) where
  x : Fin C.q → ℤ
  r : Fin C.q → ℤ
  d : Fin c → ℤ
  slots : AffineGroups

def valueOf (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c)
    (xs : List ℤ) : Var C.q c → ℤ :=
  expandCols (labels (caseRows G m C)) (modelVal xs) ∘ Sum.inl ∘ Sum.inl

def recover (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c)
    (xs : List ℤ) : Payload C :=
  let v := valueOf G m C xs
  ⟨(fun i => v (.ball (i,false))), (fun i => v (.ball (i,true))), (fun e => v (.gap e)),
    (slots m C.cut).map (List.map (rowEval v))⟩

def Payload.valid (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    {C : Choice h c} (D : Payload C) : Prop :=
  BranchOK G m C.tag C.order C.cut D.x D.r D.d D.slots

theorem recover_valid (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c)
    (xs : List ℤ) (H : check (caseNumbered G m C) xs=true) : (recover G m C xs).valid G m := by
  have P := (toNumbered_project (caseRows G m C) _).mp ((check_iff _ _).mp H).2
  have F := compact_sound G (Guarded.encode_sound (B:=bound G m)
    (f:=compactF G m C.tag C.order C.cut) P)
  exact (affineF_exact G m C.tag C.order C.cut _).mp F

def decode (G : Corridors (Fin h) (Fin c)) (m j : ℕ) (xs : List ℤ) :
    Option (Σ C : Choice h c, Payload C) := do
  let C ← (choices h c)[j]?
  if check (caseNumbered G m C) xs then
    some ⟨C,recover G m C xs⟩
  else none

theorem decode_valid (G : Corridors (Fin h) (Fin c)) (m j : ℕ) (xs : List ℤ)
    {D : Σ C : Choice h c, Payload C} (H : decode G m j xs=some D) :
    (choices h c)[j]?=some D.1 ∧ D.2.valid G m := by
  unfold decode at H
  cases E : (choices h c)[j]? with
  | none => simp [E] at H
  | some C =>
    simp only [E] at H
    change (if check (caseNumbered G m C) xs = true then
      some (⟨C,recover G m C xs⟩ : Σ K : Choice h c, Payload K) else none) = some D at H
    split at H
    · rename_i Y
      injection H with D0
      subst D
      exact ⟨rfl,recover_valid G m C xs Y⟩
    · contradiction

theorem decode_iff_numbered (G : Corridors (Fin h) (Fin c)) (m j : ℕ) (xs : List ℤ) :
    (decode G m j xs).isSome=true ↔
    ∃ A, (emitNumbered G m)[j]?=some A ∧ check A xs=true := by
  rw [numbered_has_choices G m,List.getElem?_map]
  unfold decode
  cases E : (choices h c)[j]? with
  | none => simp
  | some C => cases F : check (caseNumbered G m C) xs <;> simp [F]

def jsonTag (t : Tag h c) : Lean.Json :=
  match t with
  | .inl a => Lean.Json.mkObj [("marker",Lean.toJson a.val)]
  | .inr e => Lean.Json.mkObj [("corridor",Lean.toJson e.val)]

def jsonPayload {C : Choice h c} (D : Payload C) : Lean.Json :=
  Lean.Json.mkObj [
    ("homes",Lean.Json.arr ((List.ofFn (fun i => jsonTag (C.tag i))).toArray)),
    ("positions",Lean.toJson (List.ofFn D.x)),
    ("radii",Lean.toJson (List.ofFn D.r)),
    ("gaps",Lean.toJson (List.ofFn D.d)),
    ("order",Lean.toJson (C.order.map Fin.val)),
    ("cut",Lean.toJson C.cut),
    ("slots",Lean.toJson D.slots)]

#print axioms decode_valid
#print axioms decode_iff_numbered
end BurningVerified.Symbolic.Compact
