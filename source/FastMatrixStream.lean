import FastMatrixProject
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.FastMatrix

variable {h c : ℕ} {G : Corridors (Fin h) (Fin c)}

abbrev Decided (G : Corridors (Fin h) (Fin c)) :=
  (Tagged G × List ℤ) ⊕ List Refute.Proof

/-- Do not evaluate the second block after finding a model. -/
def chain {α : Type*} (a : α ⊕ List Refute.Proof) (b : Unit→(α ⊕ List Refute.Proof)) :
    α ⊕ List Refute.Proof :=
  match a with
  | .inl x => .inl x
  | .inr p =>
    match b () with
    | .inl x => .inl x
    | .inr q => .inr (p++q)

theorem chain_assoc {α : Type*} (a : α ⊕ List Refute.Proof) (b c : Unit→ α ⊕ List Refute.Proof) :
    chain (chain a b) c = chain a (fun _ => chain (b ()) c) := by
  cases a with
  | inl a => rfl
  | inr a =>
    cases H : b () <;> cases K : c () <;>
      simp_all [chain,List.append_assoc]

def traverse {α β : Type*} (f : α→ β ⊕ List Refute.Proof) :
    List α → β ⊕ List Refute.Proof
  | [] => .inr []
  | a::as => chain (f a) (fun _ => traverse f as)

theorem traverse_append {α β : Type*} (f : α→ β ⊕ List Refute.Proof) (xs ys : List α) :
    traverse f (xs++ys)=chain (traverse f xs) (fun _=>traverse f ys) := by
  induction xs with
  | nil =>
    cases E : traverse f ys <;> simp [traverse,chain,E]
  | cons x xs ih =>
    simp only [List.cons_append,traverse,ih,chain_assoc]

theorem traverse_map {α β γ : Type*} (f : β→ γ ⊕ List Refute.Proof) (g : α→β) (xs : List α) :
    traverse f (xs.map g)=traverse (f ∘ g) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [traverse,ih]

theorem traverse_flatMap {α β γ : Type*} (f : β→ γ ⊕ List Refute.Proof)
    (g : α→List β) (xs : List α) :
    traverse f (xs.flatMap g)=traverse (fun a => traverse f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [traverse,traverse_append,ih]

/-- Branch over one menu at a time. Preserves order exactly, not just set membership. -/
def streamMenus {ι β : Type*} (f : List (Guard ι) → β ⊕ List Refute.Proof) :
    List (List (List (Guard ι))) → List (Guard ι) → β ⊕ List Refute.Proof
  | [],pre => f pre
  | ms::rest,pre => traverse (fun g => streamMenus f rest (pre++g)) ms

theorem streamMenus_exact {ι β : Type*} (f : List (Guard ι) → β ⊕ List Refute.Proof)
    (ms : List (List (List (Guard ι)))) (pre : List (Guard ι)) :
    streamMenus f ms pre = traverse (fun g => f (pre++g)) (chooseMenus ms) := by
  induction ms generalizing pre with
  | nil => cases E : f pre <;> simp [streamMenus,chooseMenus,traverse,chain,E]
  | cons m ms ih =>
    simp only [streamMenus,chooseMenus,traverse_flatMap,traverse_map]
    apply congrArg (fun k => traverse k m)
    funext g
    rw [ih]
    simp only [Function.comp_def,List.append_assoc]

def visitTagged (m : ℕ) (C : Tagged G) : Decided G :=
  match caseAnswer m (C.forget G) with
  | .model xs => .inl (C,xs)
  | .refutation p => .inr [p]

def solveStream (G : Corridors (Fin h) (Fin c)) (m : ℕ) : Decided G :=
  traverse (fun q =>
    let fees := feeChoices m q (Thin.dim G)
    traverse (fun tag =>
      let base := baseRows G m tag ++ markRows tag
      traverse (fun order =>
        let front := base ++ orderRows order
        streamMenus (fun a =>
          traverse (fun b => visitTagged m (⟨q,tag,front++a++b⟩ : Tagged G)) fees)
          (geometryMenus G tag (gapEdges G)) []) (List.finRange q).permutations)
      (thinLayouts G q))
    (List.range (min h m+1))

theorem solveStream_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    solveStream G m = traverse (visitTagged m) (tagged G m) := by
  simp [solveStream,tagged,traverse_flatMap,traverse_map,Function.comp_def,streamMenus_exact,geometry]

#print axioms solveStream_exact
end BurningVerified.Symbolic.FastMatrix
