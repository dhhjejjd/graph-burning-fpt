import OddStreams
import Mathlib.Data.List.Perm.Basic

namespace BurningOrdinary

theorem flatten_pair {α : Type*} {n : ℕ} (f g : Fin n → List α) :
    (List.ofFn (fun i => f i ++ g i)).flatten.Perm
      ((List.ofFn f).flatten ++ (List.ofFn g).flatten) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    have pp := (ih (fun i => f i.succ) (fun i => g i.succ)).append_left (f 0 ++ g 0)
    simp only [List.append_assoc] at pp ⊢
    refine pp.trans ?_
    generalize (List.ofFn (fun i : Fin n => f i.succ)).flatten = A at *
    generalize (List.ofFn (fun i : Fin n => g i.succ)).flatten = B at *
    simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=g 0) (l₂:=A)).append_right B).append_left (f 0)

theorem flatten_insert {α : Type*} {n : ℕ}
    (f : Fin n → List α) (j : Fin n) (x : α) :
    (List.ofFn (fun i => if i = j then x::f i else f i)).flatten.Perm
      (x::(List.ofFn f).flatten) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ j =>
      have H : (0 : Fin (n+1)) ≠ j.succ := by
        intro E
        have J := congrArg Fin.val E
        change 0 = j.val+1 at J
        omega
      simp only [List.ofFn_succ,List.flatten_cons, H,if_false,Fin.succ_inj]
      exact ((ih (fun i => f i.succ) j).append_left (f 0)).trans List.perm_middle

theorem flatten_charged {α : Type*} (n : ℕ) (out : List (α×ℕ))
    (ok : ∀ z ∈ out, z.2 < n) :
    (List.ofFn (fun i : Fin n => charged out i)).flatten.Perm (out.map Prod.fst) := by
  induction out with
  | nil =>
    simp [charged]
  | cons z out ih =>
    let j : Fin n := ⟨z.2, ok z (by simp)⟩
    have fE : (fun i : Fin n => charged (z::out) i) =
      fun i => if i = j then z.1 :: charged out i else charged out i := by
      funext i
      by_cases e : i = j
      · subst i
        simp [charged,j]
      · have he : z.2 ≠ (i:ℕ) := by
          intro E
          apply e
          apply Fin.ext
          exact E.symm
        simp [charged,e,he]
    rw [fE,List.map_cons]
    exact (flatten_insert (fun i : Fin n => charged out i) j z.1).trans
      ((ih (fun z hz => ok z (by simp [hz]))).cons z.1)

theorem ofFn_selected {α : Type*} (out : List (List α×ℕ)) (n : ℕ) (h : out.length=n) :
    List.ofFn (fun i : Fin n => selectedAt out i) = out.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [List.getElem?_ofFn,dif_pos hj]
    simp [selectedAt,List.getElem?_eq_getElem (by omega : j < out.length)]
  · rw [List.getElem?_ofFn,dif_neg hj,List.getElem?_map]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The two ordinary phases provide the full partition, as a permutation
    of the single original stream once bin ownership is forgotten. -/
theorem flatten_ordinary {α : Type*} (w : α → ℕ) {xs ys : List α}
    {bs ds : List ℕ} {placed : List (α×ℕ)} {out : List (List α×ℕ)} {b : ℕ}
    (large : LargeOK w xs bs placed ds)
    (S : SmallOK w b 0 ds out)
    (ly : (out.map Prod.fst).flatten = ys) :
    (List.ofFn (fun i : Fin bs.length => charged placed i ++ selectedAt out i)).flatten.Perm (xs++ys) := by
  have hlen : ds.length = bs.length := by
    induction large with
    | nil => rfl
    | cons d later ih =>
      exact (ih (by assumption)).trans (debit_inv d).1
  have outlen := (last_carry_zero w S).1.trans hlen
  have h := large_actual_items w large
  have J := flatten_pair (fun i : Fin bs.length => charged placed i)
    (fun i => selectedAt out i)
  rw [ofFn_selected out _ outlen,ly] at J
  exact J.trans ((flatten_charged bs.length placed h.2).append_right ys |>.trans (by rw [h.1]))

#print axioms flatten_ordinary
end BurningOrdinary
