import DirectPureLift
set_option maxHeartbeats 2400000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

theorem active_eq_rat {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) (v : ℕ→ℚ)
    (V : System v (activeRows a k base)) : lin v (denseTerms a)=(k:ℚ) := by
  have A := V (low (denseTerms a) k) (by simp [activeRows])
  have B := V (before a k) (by simp [activeRows])
  exact le_antisymm A ((before_rat a k v).mp B)

theorem chart_rational_map {n : ℕ} (a : Fin (n+1)→ℤ) (P : divisor a=1)
    (k : ℤ) (base : List Row) (W : wellScoped (n+1) base) :
    RationalMap (chart a) (childSystem a k (activeRows a k base)).rows (activeRows a k base) := by
  have S : wellScoped (n+1) (activeRows a k base) :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  intro v V
  exact child_rational_push a P k _ S v V (active_eq_rat _ _ _ _ V)

def spatialSlice (a : Fin 3→ℤ) (k : ℤ) (base : List Row) : Option Planar.Answer := do
  let rows := activeRows a k base
  let result ← solvePlanar (childSystem a k rows)
  match result with
  | .inl ys => some (.inl (recoverModel a k ys))
  | .inr p => (directSliceLift a k base p).map .inr

def SliceOkay (A : Numbered) (L N : ℕ) : Planar.Answer→Prop
  | .inl xs => check A xs=true
  | .inr p => checkNumbered A p=true ∧ purePlanarTree p=true ∧
    (proofShape p).leaves≤L ∧ (proofShape p).nodes≤N

theorem spatialSlice_checked (a : Fin 3→ℤ) (k : ℤ) (base : List Row) (W : wellScoped 3 base)
    (r : Planar.Answer) (H : spatialSlice a k base=some r) :
    SliceOkay ⟨3,activeRows a k base⟩ 30 59 r := by
  let rows := activeRows a k base
  let C := childSystem a k rows
  have S : wellScoped 3 rows :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  cases E : solvePlanar C with
  | none =>
    have J : solvePlanar (childSystem a k (activeRows a k base))=none := E
    simp [spatialSlice,J] at H
  | some value =>
    cases value with
    | inl ys =>
      have J : solvePlanar (childSystem a k (activeRows a k base))=some (.inl ys) := E
      have H' : Sum.inl (recoverModel a k ys)=r := by simpa [spatialSlice,J] using H
      subst r
      exact recoverModel_checked a k rows S ys (solvePlanar_checked C (.inl ys) E)
    | inr p =>
      have J : solvePlanar (childSystem a k (activeRows a k base))=some (.inr p) := E
      have Z : (directSliceLift a k base p).map Sum.inr=some r := by
        simpa [spatialSlice,J] using H
      obtain ⟨q,F,rfl⟩ := Option.map_eq_some_iff.mp Z
      obtain ⟨K,V,T,_,_⟩ := directSliceLift_checked a k base p q F
      obtain ⟨_,L,N⟩ := solvePlanar_budget C p E
      exact ⟨K,V,by simpa only [T] using L,by simpa only [T] using N⟩

theorem spatialSlice_total (a : Fin 3→ℤ) (P : divisor a=1) (k : ℤ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ r,spatialSlice a k base=some r := by
  let rows := activeRows a k base
  let C := childSystem a k rows
  have S : wellScoped 3 rows :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have F : BoundedRelaxation ⟨3,rows⟩ :=
    BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,rows⟩) rfl
      (fun t R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) B
  have T : wellScoped 2 C.rows := childSystem_scoped a k rows
  obtain ⟨r,E⟩ := solve_planar_total C.rows T (child_bounded a k rows S F)
  have E' : solvePlanar (childSystem a k (activeRows a k base))=some r := E
  cases r with
  | inl ys => exact ⟨.inl (recoverModel a k ys),by simp [spatialSlice,E']⟩
  | inr p =>
    obtain ⟨q,Q⟩ := directSliceLift_total a P k base W p (solvePlanar_budget C p E).1
      (solvePlanar_checked C (.inr p) E)
    exact ⟨.inr q,by simp [spatialSlice,E',Q]⟩

#print axioms spatialSlice_checked
#print axioms spatialSlice_total
end BurningVerified.Symbolic.Refute.Transport
