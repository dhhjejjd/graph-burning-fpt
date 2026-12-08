import CompactEmit
import Mathlib.Data.List.Basic

namespace BurningVerified.Symbolic
deriving instance DecidableEq for Linear
deriving instance DecidableEq for Expr
deriving instance DecidableEq for Var

universe u
variable {ι : Type u}
mutual
  def formulaDec [DecidableEq ι] : (x y : Formula ι) → Decidable (x=y)
    | .le a b,.le c d => decidable_of_iff (a=c ∧ b=d) (by simp)
    | .all fs,.all gs => by
      letI := forestDec fs gs
      exact decidable_of_iff (fs=gs) (by simp)
    | .any fs,.any gs => by
      letI := forestDec fs gs
      exact decidable_of_iff (fs=gs) (by simp)
    | .le ..,.all _ | .le ..,.any _ | .all _,.le .. | .all _,.any _ | .any _,.le .. | .any _,.all _ =>
      isFalse (by intro C; cases C)
  def forestDec [DecidableEq ι] : (xs ys : List (Formula ι)) → Decidable (xs=ys)
    | [],[] => isTrue rfl
    | x::xs,y::ys => by
      letI := formulaDec x y
      letI := forestDec xs ys
      exact decidable_of_iff (x=y ∧ xs=ys) (by simp)
    | [],_::_ | _::_,[] => isFalse (by intro C; cases C)
end

instance [DecidableEq ι] : DecidableEq (Formula ι) := formulaDec

def labels [DecidableEq ι] (rs : List (SparseRow ι)) : List ι :=
  (rs.flatMap fun row => row.terms.map Prod.fst).eraseDups

theorem label_mem [DecidableEq ι] {rs : List (SparseRow ι)} {r : SparseRow ι} (R : r∈rs)
    {t : Term ι} (T : t∈r.terms) : t.1∈labels rs := by
  simp only [labels,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
  exact ⟨r,R,t,T,rfl⟩

structure Numbered where
  width : ℕ
  rows : List (SparseRow ℕ)

def toNumbered [DecidableEq ι] (rs : List (SparseRow ι)) : Numbered :=
  let names := labels rs
  ⟨names.length,rs.map fun r => ⟨r.terms.map (fun (i,k) => (names.idxOf i,k)),r.rhs⟩⟩

def restrictCols (names : List ι) (v : ι → ℤ) (i : ℕ) : ℤ :=
  ((names[i]?).map v).getD 0

def expandCols [DecidableEq ι] (names : List ι) (v : ℕ → ℤ) (i : ι) : ℤ :=
  v (names.idxOf i)

theorem dot_idx [DecidableEq ι] (names : List ι) (v : ℕ → ℤ) (terms : List (Term ι)) :
    dot v (terms.map fun (i,k) => (names.idxOf i,k)) =
      dot (expandCols names v) terms := by
  simp [dot,List.map_map,Function.comp_def,expandCols]

theorem dot_congr_terms (terms : List (Term ι)) (v w : ι → ℤ)
    (H : ∀ t∈terms,v t.1 = w t.1) : dot v terms = dot w terms := by
  unfold dot
  congr 1
  apply List.map_congr_left
  intro t T
  change t.2*v t.1=t.2*w t.1
  rw [H t T]

theorem toNumbered_project [DecidableEq ι] (rs : List (SparseRow ι)) (v : ℕ → ℤ) :
    (∀ r∈(toNumbered rs).rows,r.holds v) ↔
    ∀ r∈rs,r.holds (expandCols (labels rs) v) := by
  simp only [toNumbered,List.forall_mem_map,SparseRow.holds,dot_idx]

theorem toNumbered_extend [DecidableEq ι] (rs : List (SparseRow ι)) (v : ι → ℤ)
    (H : ∀ r∈rs,r.holds v) :
    ∀ r∈(toNumbered rs).rows,r.holds (restrictCols (labels rs) v) := by
  apply (toNumbered_project rs _).mpr
  intro r R
  unfold SparseRow.holds
  rw [dot_congr_terms r.terms _ v]
  · exact H r R
  · intro t T
    have L := List.getElem?_idxOf (label_mem R T)
    simp [restrictCols,expandCols,L]

theorem number_feasible_iff [DecidableEq ι] (rs : List (SparseRow ι)) :
    (∃ v : ℕ → ℤ, ∀ r∈(toNumbered rs).rows,r.holds v) ↔
    ∃ v : ι → ℤ, ∀ r∈rs,r.holds v := by
  constructor
  · rintro ⟨v,V⟩
    exact ⟨_,(toNumbered_project rs v).mp V⟩
  · rintro ⟨v,V⟩
    exact ⟨_,toNumbered_extend rs v V⟩

theorem column_valid [DecidableEq ι] (rs : List (SparseRow ι))
    {r : SparseRow ℕ} (R : r∈(toNumbered rs).rows) {t : Term ℕ} (T : t∈r.terms) :
    t.1<(toNumbered rs).width := by
  obtain ⟨source,S,rfl⟩ := List.mem_map.mp R
  obtain ⟨orig,A,rfl⟩ := List.mem_map.mp T
  exact List.idxOf_lt_length_iff.mpr (label_mem S A)

def modelVal (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

def check (data : Numbered) (xs : List ℤ) : Bool :=
  (xs.length == data.width) && data.rows.all (fun r => decide (dot (modelVal xs) r.terms ≤ r.rhs))

theorem check_iff (data : Numbered) (xs : List ℤ) :
    check data xs=true ↔ xs.length=data.width ∧ ∀ r∈data.rows,r.holds (modelVal xs) := by
  simp [check,List.all_eq_true,SparseRow.holds]

theorem normalized_model_complete [DecidableEq ι] (rs : List (SparseRow ι)) (v : ι → ℤ)
    (H : ∀ r∈rs,r.holds v) :
    check (toNumbered rs) ((labels rs).map v)=true := by
  have V : modelVal ((labels rs).map v) = restrictCols (labels rs) v := by
    funext i
    simp [modelVal,restrictCols,List.getElem?_map]
  apply (check_iff _ _).mpr
  exact ⟨by simp [toNumbered], V.symm ▸ toNumbered_extend rs v H⟩

namespace Compact
open Corridors

def emitNumbered {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ) : List Numbered :=
  (emit G m).map fun s => toNumbered s.2

theorem emit_numbered_iff {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ A∈emitNumbered G m, ∃ xs, check A xs=true) ↔ ∃ s∈emit G m, Feasible s := by
  simp only [emitNumbered,List.mem_map]
  constructor
  · rintro ⟨A,⟨s,S,rfl⟩,xs,Y⟩
    exact ⟨s,S,(number_feasible_iff s.2).mp ⟨_,((check_iff _ _).mp Y).2⟩⟩
  · rintro ⟨s,S,v,V⟩
    exact ⟨_,⟨s,S,rfl⟩,_,normalized_model_complete s.2 v V⟩

#print axioms emit_numbered_iff
end Compact
end BurningVerified.Symbolic
