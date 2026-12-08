import TotalBits
import ChartSweep
set_option maxHeartbeats 6200000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Fourier Refute.Planar

def proofBatchBits (ps : List Proof) : ℕ := (ps.map fun p=>integerBitUnits (proofIntegers p)).sum

def matrixBitBudget (c h : ℕ) (A : Numbered) : ℕ :=
  signedBinaryBudget c A.width (selectedGlobalHeight c h A.width+1) A.rows.length

theorem scanned_bits (c : ℕ) (G : UniformFlatness c) (ms : List Numbered) (h : ℕ)
    (S : ∀ A∈ms,wellScoped A.width A.rows ∧ BoundedRelaxation A ∧ matrixHeight A h ∧
      ¬∃ xs,check A xs=true) :
    ∃ ps,scan id ms ps=true ∧ proofBatchBits ps≤(ms.map (matrixBitBudget c h)).sum := by
  induction ms with
  | nil => exact ⟨[],rfl,by simp [proofBatchBits]⟩
  | cons A ms ih =>
    obtain ⟨W,B,H,N⟩ := S A (by simp)
    obtain ⟨p,P,_,J⟩ := exists_checked_signedBinary_refutation c h G A W B H N
    obtain ⟨ps,E,R⟩ := ih (fun a M=>S a (List.mem_cons_of_mem _ M))
    exact ⟨p::ps,by simp [scan,P,E],by simpa only [proofBatchBits,List.map_cons,List.sum_cons,matrixBitBudget] using Nat.add_le_add J R⟩

theorem fastMatrices_certificate_bits (c h : ℕ) (F : UniformFlatness c)
    (G : Corridors (Fin p) (Fin q)) (m : ℕ)
    (R : ∀ A∈matrices G m,matrixHeight A h) :
    ¬BandSymbolicFeasible G m ↔
      ∃ ps,refute G m ps=true ∧ proofBatchBits ps≤((matrices G m).map (matrixBitBudget c h)).sum := by
  constructor
  · intro N
    have W (A : Numbered) (Z : A∈matrices G m) :
        wellScoped A.width A.rows ∧ BoundedRelaxation A ∧ matrixHeight A h ∧ ¬∃ xs,check A xs=true := by
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp Z
      exact ⟨boxMatrix_scoped (m:=m) s,rational_addBox _ _,R _ Z,fun X=>
        N ((matrices_exact G m).mp ⟨boxMatrix m s,Z,X⟩)⟩
    obtain ⟨ps,E,P⟩ := scanned_bits c F _ h W
    rw [matrices,scan_map_eq] at E
    exact ⟨ps,E,P⟩
  · rintro ⟨ps,E,_⟩
    exact refute_sound G m ps E

#print axioms fastMatrices_certificate_bits
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix Symbolic.Refute Symbolic.Refute.Transport

theorem graph_burn_refutation_bits {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) (c : ℕ) (F : UniformFlatness c) :
    ∃ h p, ∃ C : Corridors (Fin h) (Fin p), ∃ iso : C.Vertex ≃ V,
      (∀ u v,C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m height, (∀ A∈matrices C m,matrixHeight A height) →
        ((¬∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ ps,refute C m ps=true ∧ proofBatchBits ps≤((matrices C m).map (matrixBitBudget c height)).sum) := by
  obtain ⟨h,p,C,iso,E,K⟩ := leaf_matrix_reduction_with_bounds G conn
  refine ⟨h,p,C,iso,E,?_⟩
  intro m j H
  obtain ⟨_,_,X⟩ := K m
  have Y := (matrices_exact C m).symm.trans X.symm
  exact (not_congr Y).symm.trans (fastMatrices_certificate_bits c j F C m H)

#print axioms graph_burn_refutation_bits
end BurningVerified.LeafBounds
