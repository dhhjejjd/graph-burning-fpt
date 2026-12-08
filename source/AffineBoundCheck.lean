import AffineWidth
open scoped BigOperators
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

structure BoundUse where
  factor : ℕ
  rows : List Use

def checkBoundUse {n : ℕ} (base : List Row) (u : QVec n) (b : ℚ) (C : BoundUse) : Bool :=
  match combine base C.rows with
  | none => false
  | some r =>
    decide (0<C.factor) && scopeCheck n [r] &&
      (List.finRange n).all (fun j=>decide ((coeffOf n r.terms j:ℚ)=(C.factor:ℚ)*u j)) &&
      decide ((r.rhs:ℚ)≤(C.factor:ℚ)*b)

theorem checkBoundUse_sound {n : ℕ} (base : List Row) (u : QVec n) (b : ℚ) (C : BoundUse)
    (E : checkBoundUse base u b C=true) (v : ℕ→ℚ) (P : System v base) :
    qdotN u (fun i=>v i.val)≤b := by
  unfold checkBoundUse at E
  split at E
  · contradiction
  · rename_i r R
    simp only [Bool.and_eq_true,decide_eq_true_eq] at E
    obtain ⟨⟨⟨F,S⟩,A⟩,B⟩ := E
    have W := (scoped_exact _ _).mp S
    have Eq (j : Fin n) : (coeffOf n r.terms j:ℚ)=(C.factor:ℚ)*u j :=
      of_decide_eq_true (List.all_eq_true.mp A j (List.mem_finRange j))
    have X := combine_sound_rational _ _ _ R v P
    unfold Holds at X
    rw [sparse_lin _ (W r (by simp))] at X
    have H : qform (coeffOf n r.terms) (fun i=>v i.val)=(C.factor:ℚ)*qdotN u (fun i=>v i.val) := by
      unfold qdotN qform
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Eq,mul_assoc]
    rw [H] at X
    exact (mul_le_mul_iff_of_pos_left (by exact_mod_cast F)).mp (X.trans B)

structure AffineBoxUse (n : ℕ) where
  origin : QVec n
  generators : Fin n → QVec n
  inverse : Fin n → QVec n
  plus : Fin n → BoundUse
  minus : Fin n → BoundUse

def checkInverse {n : ℕ} (V U : Fin n → QVec n) : Bool :=
  (List.finRange n).all fun i=>
    (List.finRange n).all fun j=>decide ((∑ k,V k i*U k j)=if i=j then 1 else 0)

def checkAffineBox {n : ℕ} (base : List Row) (C : AffineBoxUse n) : Bool :=
  checkInverse C.generators C.inverse &&
    (List.finRange n).all (fun j=>
      let u := C.inverse j
      let b := qdotN u C.origin
      checkBoundUse base u (2+b) (C.plus j) &&
        checkBoundUse base (-u) (2-b) (C.minus j))

theorem checkInverse_reconstruct {n : ℕ} (o : QVec n) (V U : Fin n→QVec n) (x : QVec n)
    (H : checkInverse V U=true) :
    qchart o V (fun j=>qdotN (U j) (x-o))=x := by
  have M (i j : Fin n) : (∑ k,V k i*U k j)=if i=j then 1 else 0 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H i (List.mem_finRange i)) j (List.mem_finRange j))
  funext i
  have A : (∑ j,qdotN (U j) (x-o)*V j i) = ∑ k,((∑ j,V j i*U j k)*(x k-o k)) := by
    unfold qdotN
    simp only [Finset.sum_mul,Pi.sub_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change o i+(∑ j,qdotN (U j) (x-o)*V j i)=x i
  rw [A]
  simp only [M,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ H
    simp [Ne.symm H]
  · simp

theorem checkAffineBox_sound {n : ℕ} (base : List Row) (C : AffineBoxUse n)
    (H : checkAffineBox base C=true) (v : ℕ→ℚ) (P : System v base) :
    ∃ y : QVec n,(∀ j,|y j|≤2) ∧ qchart C.origin C.generators y=(fun i=>v i.val) := by
  let x : QVec n := fun i=>v i.val
  let y : QVec n := fun j=>qdotN (C.inverse j) (x-C.origin)
  have F := (Bool.and_eq_true_iff.mp H)
  refine ⟨y,?_,checkInverse_reconstruct _ _ _ x F.1⟩
  intro j
  have J := Bool.and_eq_true_iff.mp (List.all_eq_true.mp F.2 j (List.mem_finRange j))
  have A := checkBoundUse_sound _ _ _ _ J.1 v P
  have B := checkBoundUse_sound _ _ _ _ J.2 v P
  have X : y j=qdotN (C.inverse j) x-qdotN (C.inverse j) C.origin := by
    simp [y,qdotN,mul_sub,Finset.sum_sub_distrib]
  have Y : qdotN (-C.inverse j) x= -qdotN (C.inverse j) x := by
    simp [qdotN]
  change qdotN (C.inverse j) x≤_ at A
  change qdotN (-C.inverse j) x≤_ at B
  rw [Y] at B
  rw [X,abs_le]
  exact ⟨by linarith only [B],by linarith only [A]⟩

#print axioms checkBoundUse_sound
#print axioms checkAffineBox_sound
end BurningVerified.Symbolic.Refute.Transport
