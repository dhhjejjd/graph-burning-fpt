import SymbolicBranch

namespace BurningVerified.Symbolic
open Corridors CapacityList
universe u v
variable {α : Type u} {β : Type v}

/-- Number rows by j, and place exactly cap slots in each row. -/
def slotLayout (f : ℕ → ℕ → α) (j : ℕ) : List ℕ → List (List α)
  | [] => []
  | cap::caps => ((List.range cap).map (f j)) :: slotLayout f (j+1) caps

theorem slotLayout_shape (f : ℕ → ℕ → α) (j : ℕ) (caps : List ℕ) :
    (slotLayout f j caps).map List.length = caps := by
  induction caps generalizing j <;> simp [slotLayout, *]

theorem slotLayout_map (f : ℕ → ℕ → α) (g : α → β) (j : ℕ) (caps : List ℕ) :
    (slotLayout f j caps).map (List.map g) = slotLayout (fun j i => g (f j i)) j caps := by
  induction caps generalizing j <;> simp [slotLayout,List.map_map,Function.comp_def, *]

theorem RowsZ.shape {m : ℕ} {ds : List ℤ} {caps : List ℕ} {xs : AffineGroups}
    (H : RowsZ m ds caps xs) : xs.map List.length = caps := by
  induction H <;> simp [*]

def fill (xs : List (List α)) (d : α) (j i : ℕ) : α :=
  ((xs[j]?).bind fun row => row[i]?).getD d

theorem shift_layout (f : ℕ → ℕ → α) (j : ℕ) (caps : List ℕ) :
    slotLayout (fun j i => f (j+1) i) j caps = slotLayout f (j+1) caps := by
  induction caps generalizing j <;> simp [slotLayout, *]

theorem slotLayout_fill (xs : List (List α)) (d : α) :
    slotLayout (fill xs d) 0 (xs.map List.length) = xs := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    simp only [List.map_cons,slotLayout,List.cons.injEq]
    constructor
    · have E : ((List.range row.length).map (fill (row::xs) d 0)) = List.ofFn (fun i : Fin row.length => row[i.val]) := by
        apply List.ext_getElem
        · simp
        · intro i a b
          have I : i<row.length := by simpa using a
          simp [fill,I]
      rw [E,List.ofFn_getElem]
    · rw [← shift_layout]
      exact ih

#print axioms slotLayout_fill
end BurningVerified.Symbolic
