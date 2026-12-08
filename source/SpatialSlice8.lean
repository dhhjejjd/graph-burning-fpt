import PlanarAdjustedSolver
set_option maxHeartbeats 2400000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def spatialSlice8 (a : Fin 3→ℤ) (k : ℤ) (base : List Row) : Option Planar.Answer := do
  let rows := activeRows a k base
  let result ← solvePlanar8 (childSystem a k rows)
  match result with
  | .inl ys => some (.inl (recoverModel a k ys))
  | .inr p => (directSliceLift a k base p).map .inr

theorem spatialSlice8_checked (a : Fin 3→ℤ) (k : ℤ) (base : List Row) (W : wellScoped 3 base)
    (r : Planar.Answer) (H : spatialSlice8 a k base=some r) :
    SliceOkay ⟨3,activeRows a k base⟩ 18 35 r := by
  let rows := activeRows a k base
  let C := childSystem a k rows
  have S : wellScoped 3 rows :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  cases E : solvePlanar8 C with
  | none =>
    have J : solvePlanar8 (childSystem a k (activeRows a k base))=none := E
    simp [spatialSlice8,J] at H
  | some value =>
    cases value with
    | inl ys =>
      have J : solvePlanar8 (childSystem a k (activeRows a k base))=some (.inl ys) := E
      have H' : Sum.inl (recoverModel a k ys)=r := by simpa [spatialSlice8,J] using H
      subst r
      exact recoverModel_checked a k rows S ys (solvePlanar8_checked C.rows (.inl ys) E)
    | inr p =>
      have J : solvePlanar8 (childSystem a k (activeRows a k base))=some (.inr p) := E
      have Z : (directSliceLift a k base p).map Sum.inr=some r := by
        simpa [spatialSlice8,J] using H
      obtain ⟨q,F,rfl⟩ := Option.map_eq_some_iff.mp Z
      obtain ⟨K,V,T,_,_⟩ := directSliceLift_checked a k base p q F
      obtain ⟨_,_,L,N⟩ := solvePlanar8_checked C.rows (.inr p) E
      exact ⟨K,V,by simpa only [T] using L,by simpa only [T] using N⟩

theorem spatialSlice8_total (a : Fin 3→ℤ) (P : divisor a=1) (k : ℤ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) :
    ∃ r,spatialSlice8 a k base=some r := by
  let rows := activeRows a k base
  let C := childSystem a k rows
  have S : wellScoped 3 rows :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have F : BoundedRelaxation ⟨3,rows⟩ :=
    BoundedRelaxation.push (A:=⟨3,base⟩) (B:=⟨3,rows⟩) rfl
      (fun t R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) B
  have T : wellScoped 2 C.rows := childSystem_scoped a k rows
  obtain ⟨r,E,J⟩ := solvePlanar8_total C.rows T (child_bounded a k rows S F)
  have E' : solvePlanar8 (childSystem a k (activeRows a k base))=some r := E
  cases r with
  | inl ys => exact ⟨.inl (recoverModel a k ys),by simp [spatialSlice8,E']⟩
  | inr p =>
    obtain ⟨q,Q⟩ := directSliceLift_total a P k base W p J.2.1 J.1
    exact ⟨.inr q,by simp [spatialSlice8,E',Q]⟩

#print axioms spatialSlice8_checked
#print axioms spatialSlice8_total
end BurningVerified.Symbolic.Refute.Transport
