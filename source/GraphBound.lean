import GraphBits
set_option maxHeartbeats 6000000
namespace BurningVerified.Symbolic.Refute.Transport

theorem selectedGlobalHeight_mono (c h : ℕ) {a b : ℕ} (D : a≤b) :
    selectedGlobalHeight c h a≤selectedGlobalHeight c h b := by
  let p := selectedHeightFactor c a
  let q := selectedHeightFactor c b
  have K : p≤q := Nat.add_le_add_right (levelFactor_mono c D) _
  have E : (p+2)*(a+1)≤(q+2)*(b+1) :=
    Nat.mul_le_mul (Nat.add_le_add_right K _) (Nat.add_le_add_right D _)
  have F : ((p+2)*(a+1))^a≤((q+2)*(b+1))^b :=
    (Nat.pow_le_pow_left E a).trans (Nat.pow_le_pow_right (by positivity) D)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul K F)

theorem signedBinaryBudget_mono (c : ℕ) {d e h k r s : ℕ} (D : d≤e) (H : h≤k) (R : r≤s) :
    signedBinaryBudget c d h r≤signedBinaryBudget c e k s := by
  have A : treeNodeBudget c d≤treeNodeBudget c e := by
    unfold treeNodeBudget
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (cubicBudgetBase_mono c D) d).trans
      (Nat.pow_le_pow_right (cubicBudgetBase_pos c e) D))
  have B : nodeFieldBudget d≤nodeFieldBudget e := by
    unfold nodeFieldBudget
    apply max_le_max
    · omega
    · have P : (max 1 d)^(d+1)≤(max 1 e)^(e+1) :=
        (Nat.pow_le_pow_left (max_le_max le_rfl D) _).trans
          (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Nat.add_le_add_right D _))
      omega
  have C : payloadHeightBudget d h≤payloadHeightBudget e k := by
    unfold payloadHeightBudget payloadPolyExponent farkasHeight
    gcongr
  have E : outputScalarCeiling c d h r≤outputScalarCeiling c e k s := by
    unfold outputScalarCeiling
    exact max_le_max (Nat.pow_le_pow_right (by decide) C) (max_le_max D (Nat.add_le_add R A))
  exact Nat.mul_le_mul (Nat.mul_le_mul A B) (Nat.add_le_add_right (log2_monotone_nat E) _)

end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Fourier

def rowPeak (d : ℕ) (r : Refute.Row) : ℕ :=
  max r.rhs.natAbs ((Finset.univ : Finset (Fin d)).sup fun i=>(coeffOf d r.terms i).natAbs)
def matrixPeak (A : Numbered) : ℕ :=
  (Finset.univ : Finset (Fin A.rows.length)).sup fun i=>rowPeak A.width (A.rows.get i)
def batchHeight (ms : List Numbered) : ℕ :=
  ((Finset.univ : Finset (Fin ms.length)).sup fun i=>matrixPeak (ms.get i)).log2+1
def batchRows (ms : List Numbered) : ℕ :=
  (Finset.univ : Finset (Fin ms.length)).sup fun i=>(ms.get i).rows.length

theorem batch_height {ms : List Numbered} {A : Numbered} (W : A∈ms) :
    matrixHeight A (batchHeight ms) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp W
  intro r R
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp R
  have D : matrixPeak (ms.get i)≤
      (Finset.univ : Finset (Fin ms.length)).sup (fun i=>matrixPeak (ms.get i)) :=
    Finset.le_sup (f:=fun x=>matrixPeak (ms.get x)) (Finset.mem_univ i)
  have E : rowPeak (ms.get i).width ((ms.get i).rows.get j)≤matrixPeak (ms.get i) :=
    Finset.le_sup (f:=fun k=>rowPeak (ms.get i).width ((ms.get i).rows.get k)) (Finset.mem_univ j)
  have F : rowPeak (ms.get i).width ((ms.get i).rows.get j)≤2^(batchHeight ms) :=
    ((E.trans D).trans_lt Nat.lt_log2_self).le
  refine ⟨(le_max_left _ _).trans F,fun k=>?_⟩
  exact (Finset.le_sup (f:=fun l=>(coeffOf _ ((ms.get i).rows.get j).terms l).natAbs)
    (Finset.mem_univ k)).trans ((le_max_right _ _).trans F)

theorem batch_rows {ms : List Numbered} {A : Numbered} (W : A∈ms) :
    A.rows.length≤batchRows ms := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp W
  exact Finset.le_sup (f:=fun x=>(ms.get x).rows.length) (Finset.mem_univ i)

def uniformBatchBudget (c D : ℕ) (ms : List Numbered) : ℕ :=
  signedBinaryBudget c D (selectedGlobalHeight c (batchHeight ms) D+1) (batchRows ms)

theorem budget_map_sum (c D : ℕ) (ms : List Numbered) (W : ∀ A∈ms,A.width≤D) :
    (ms.map (matrixBitBudget c (batchHeight ms))).sum≤ms.length*uniformBatchBudget c D ms := by
  have L (A : Numbered) (M : A∈ms) : matrixBitBudget c (batchHeight ms) A≤uniformBatchBudget c D ms := by
    apply signedBinaryBudget_mono c (W A M)
      (Nat.add_le_add_right (selectedGlobalHeight_mono c (batchHeight ms) (W A M)) _) (batch_rows M)
  simpa only [List.length_map,Nat.nsmul_eq_mul] using
    List.sum_le_card_nsmul (ms.map (matrixBitBudget c (batchHeight ms))) (uniformBatchBudget c D ms)
      (by intro x Z; obtain ⟨a,A,rfl⟩ := List.mem_map.mp Z; exact L a A)

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix Symbolic.Refute Symbolic.Refute.Transport

theorem graph_burn_certified_bit_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) (c : ℕ) (F : UniformFlatness c) :
    ∃ h p, ∃ C : Corridors (Fin h) (Fin p), ∃ iso : C.Vertex ≃ V,
      (∀ u v,C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m, (¬∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ ps,refute C m ps=true ∧ proofBatchBits ps≤scheduleBudget (21*maxLeaves G+2)*
           uniformBatchBudget c (63*maxLeaves G+3) (matrices C m) := by
  obtain ⟨h,p,C,iso,E,K⟩ := leaf_matrix_reduction_with_bounds G conn
  refine ⟨h,p,C,iso,E,?_⟩
  intro m
  obtain ⟨Count,Width,X⟩ := K m
  let ms := matrices C m
  have Y := (matrices_exact C m).symm.trans X.symm
  rw [← not_congr Y]
  have H : ∀ A∈ms,matrixHeight A (batchHeight ms) := fun _ A=>batch_height A
  have P := fastMatrices_certificate_bits c (batchHeight ms) F C m H
  constructor
  · intro N
    obtain ⟨ps,S,Z⟩ := P.mp N
    exact ⟨ps,S,Z.trans ((budget_map_sum c _ ms Width).trans (Nat.mul_le_mul_right _ Count))⟩
  · rintro ⟨ps,S,_⟩
    exact refute_sound C m ps S

#print axioms graph_burn_certified_bit_budget
end BurningVerified.LeafBounds
