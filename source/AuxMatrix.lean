import ChartCompile
open scoped BigOperators
set_option maxHeartbeats 4300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def vectorDen {n : ℕ} (v : QVec n) : ℕ := ∏ j,(v j).den

theorem vectorDen_pos {n : ℕ} (v : QVec n) : 0<vectorDen v := by
  classical
  unfold vectorDen
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s I ih =>
    rw [Finset.prod_insert I]
    exact Nat.mul_pos (v i).den_pos ih

def integralVector {n : ℕ} (v : QVec n) (j : Fin n) : ℤ :=
  Planar.scaleQ (vectorDen v) (v j)

theorem integralVector_eval {n : ℕ} (v x : QVec n) :
    qform (integralVector v) x=(vectorDen v:ℚ)*qdotN v x := by
  unfold qform qdotN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have D : (v j).den∣vectorDen v := Finset.dvd_prod_of_mem (fun i=>(v i).den) (Finset.mem_univ j)
  rw [integralVector,Planar.scaleQ_exact _ _ D,mul_assoc]

def genUpper {n : ℕ} (v : QVec n) (T : ℕ) : Row :=
  denseRow (integralVector v) ((vectorDen v:ℤ)*T)

theorem genUpper_exact {n : ℕ} (v : QVec n) (T : ℕ) (x : ℕ→ℚ) :
    Holds x (genUpper v T) ↔ qdotN v (fun i=>x i.val)≤(T:ℚ) := by
  change lin x (denseTerms (integralVector v))≤(((vectorDen v:ℤ)*T:ℤ):ℚ) ↔ _
  rw [lin_dense,integralVector_eval,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast vectorDen_pos v)

def signRow {n : ℕ} (i : Fin n) (positive : Bool) : Row :=
  denseRow (fun j=>if j=i then (if positive then -1 else 1) else 0) (-1)

theorem signRow_exact {n : ℕ} (i : Fin n) (positive : Bool) (x : ℕ→ℚ) :
    Holds x (signRow i positive) ↔ if positive then 1≤x i.val else x i.val≤ -1 := by
  change lin x (denseTerms (fun j=>if j=i then (if positive then -1 else 1) else 0))≤((-1:ℤ):ℚ) ↔ _
  rw [lin_dense]
  unfold qform
  cases positive <;>
    simp [apply_ite,ite_mul,Finset.sum_ite_eq',Int.cast_neg]

def auxiliaryRows {n : ℕ} (C : AffineBoxUse n) (T : ℕ) : List Row :=
  (List.finRange n).flatMap (fun j=>[genUpper (C.generators j) T,genUpper (-C.generators j) T])

def auxMatrix {n : ℕ} (C : AffineBoxUse n) (T : ℕ) (i : Fin n) (positive : Bool) : Numbered :=
  ⟨n,signRow i positive::auxiliaryRows C T⟩

def allAuxMatrices {n : ℕ} (C : AffineBoxUse n) (T : ℕ) : List Numbered :=
  (List.finRange n).flatMap (fun i=>[auxMatrix C T i false,auxMatrix C T i true])

theorem allAuxMatrices_count {n : ℕ} (C : AffineBoxUse n) (T : ℕ) :
    (allAuxMatrices C T).length=2*n := by
  simp [allAuxMatrices,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem auxMatrix_rowCount {n : ℕ} (C : AffineBoxUse n) (T : ℕ) (i : Fin n) (positive : Bool) :
    (auxMatrix C T i positive).rows.length=2*n+1 := by
  simp [auxMatrix,auxiliaryRows,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem qdotN_neg_left {n : ℕ} (a x : QVec n) : qdotN (-a) x= -qdotN a x := by
  simp [qdotN]

theorem qdotN_comm {n : ℕ} (a x : QVec n) : qdotN a x=qdotN x a := by
  unfold qdotN
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

theorem auxiliaryRows_exact {n : ℕ} (C : AffineBoxUse n) (T : ℕ) (x : ℕ→ℚ) :
    System x (auxiliaryRows C T) ↔ ∀ j, |qdotN (fun i=>x i.val) (C.generators j)|≤(T:ℚ) := by
  unfold System auxiliaryRows
  simp only [List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro W j
    have A := (genUpper_exact (C.generators j) T x).mp (W _ ⟨j,Or.inl rfl⟩)
    have B := (genUpper_exact (-C.generators j) T x).mp (W _ ⟨j,Or.inr rfl⟩)
    rw [qdotN_neg_left] at B
    rw [qdotN_comm]
    exact abs_le.mpr ⟨by linarith only [B],A⟩
  · rintro W _ ⟨j,rfl|rfl⟩
    · apply (genUpper_exact _ _ _).mpr
      rw [qdotN_comm]
      exact (abs_le.mp (W j)).2
    · apply (genUpper_exact _ _ _).mpr
      rw [qdotN_neg_left,qdotN_comm]
      have P := (abs_le.mp (W j)).1
      linarith only [P]

theorem auxMatrix_rational_exact {n : ℕ} (C : AffineBoxUse n) (T : ℕ) (i : Fin n)
    (positive : Bool) (x : ℕ→ℚ) :
    System x (auxMatrix C T i positive).rows ↔
      (if positive then 1≤x i.val else x i.val≤ -1) ∧
      ∀ j, |qdotN (fun i=>x i.val) (C.generators j)|≤(T:ℚ) := by
  change System x (signRow i positive::auxiliaryRows C T) ↔ _
  have E : System x (signRow i positive::auxiliaryRows C T) ↔
      Holds x (signRow i positive) ∧ System x (auxiliaryRows C T) := by
    simp [System]
  rw [E,signRow_exact,auxiliaryRows_exact]

#print axioms auxMatrix_rational_exact
end BurningVerified.Symbolic.Refute.Transport
