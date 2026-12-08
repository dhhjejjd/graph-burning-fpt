import FullSlack
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
open scoped BigOperators
set_option maxHeartbeats 6500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier
open Set

abbrev RVec (d : ℕ) := Fin d→ℝ

def realDot {d : ℕ} (a : Fin d→ℤ) (x : RVec d) : ℝ := ∑ i,(a i:ℝ)*x i

def realClip {d : ℕ} (base : List Row) (b : ℝ) : Set (RVec d) :=
  (Set.univ.pi (fun _=>Set.Icc (-b) b)) ∩
    ⋂ i : Fin base.length,{x | realDot (coeffOf d (base.get i).terms) x≤(base.get i).rhs}

theorem realDot_continuous {d : ℕ} (a : Fin d→ℤ) : Continuous (realDot a) := by
  unfold realDot
  exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))

theorem realClip_convex {d : ℕ} (base : List Row) (b : ℝ) : Convex ℝ (realClip (d:=d) base b) := by
  apply Convex.inter (convex_pi (fun _ _=>convex_Icc _ _))
  apply convex_iInter
  intro i x X y Y a t A T K
  change realDot _ x≤_ at X
  change realDot _ y≤_ at Y
  change realDot _ (a•x+t•y)≤_
  have J : realDot (coeffOf d (base.get i).terms) (a•x+t•y)=
      a*realDot (coeffOf d (base.get i).terms) x+t*realDot (coeffOf d (base.get i).terms) y := by
    simp only [realDot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  rw [J]
  have L := add_le_add (mul_le_mul_of_nonneg_left X A) (mul_le_mul_of_nonneg_left Y T)
  rwa [← add_mul,K,one_mul] at L

theorem realClip_compact {d : ℕ} (base : List Row) (b : ℝ) : IsCompact (realClip (d:=d) base b) := by
  apply (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right
  exact isClosed_iInter (fun _=>isClosed_le (realDot_continuous _) continuous_const)

theorem rational_in_realClip {d : ℕ} {base : List Row} (W : wellScoped d base)
    (b : ℚ) (B : ∀ v,System v base→∀ i<d,|v i|≤b) (x : QVec d)
    (X : System (extendRat x) base) : (fun j=>(x j:ℝ))∈realClip base ((b:ℝ)+1) := by
  refine ⟨?_,Set.mem_iInter.mpr (fun i=>?_ )⟩
  · intro j _
    change (-((b:ℝ)+1)≤(x j:ℝ)) ∧ ((x j:ℝ)≤(b:ℝ)+1)
    have H := B (extendRat x) X j j.isLt
    rw [extendRat_fin] at H
    have J : |(x j:ℝ)|≤(b:ℝ) := by exact_mod_cast H
    obtain ⟨C,D⟩ := abs_le.mp J
    exact ⟨by linarith only [C],by linarith only [D]⟩
  · change realDot (coeffOf d (base.get i).terms) (fun j=>(x j:ℝ))≤(base.get i).rhs
    have A := X _ (List.get_mem _ i)
    change lin (extendRat x) (base.get i).terms≤_ at A
    rw [← rationalRow_eq_lin _ (W _ (List.get_mem _ i))] at A
    change (∑ j,(coeffOf d (base.get i).terms j:ℚ)*x j) ≤ _ at A
    unfold realDot
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using (Rat.cast_le (K:=ℝ)).mpr A

theorem realClip_lattice_free {d : ℕ} {base : List Row} (W : wellScoped d base)
    (N : ¬∃ xs,check ⟨d,base⟩ xs=true) (b : ℝ) : ∀ z : Fin d→ℤ,(fun j=>(z j:ℝ))∉realClip base b := by
  intro z Z
  apply N
  refine ⟨List.ofFn z,(check_iff _ _).mpr ⟨List.length_ofFn,?_⟩⟩
  intro r R
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp R
  have A := (Set.mem_iInter.mp Z.2) i
  change realDot (coeffOf d (base.get i).terms) (fun j=>(z j:ℝ))≤(base.get i).rhs at A
  unfold realDot at A
  change dot (modelVal (List.ofFn z)) (base.get i).terms≤_
  rw [sparse_dot _ (W _ (List.get_mem _ i))]
  unfold _root_.BurningVerified.Symbolic.Refute.Lattice.form
  have E (j : Fin d) : modelVal (List.ofFn z) j.val=z j := by
    simp [modelVal]
  simp only [E]
  apply (Int.cast_le (R:=ℝ)).mp
  simpa only [Int.cast_sum,Int.cast_mul] using A

theorem realClip_interior {d : ℕ} {base : List Row} (W : wellScoped d base)
    (b : ℚ) (B : ∀ v,System v base→∀ i<d,|v i|≤b) (F : SpansFull (d:=d) base) :
    (interior (realClip (d:=d) base ((b:ℝ)+1))).Nonempty := by
  classical
  obtain ⟨x,X,J⟩ := full_strict_point W F
  let b' := (b:ℝ)+1
  let g (i : Fin base.length) : Set (RVec d) :=
    if ∃ j : Fin d,coeffOf d (base.get i).terms j≠0 then
      {y | realDot (coeffOf d (base.get i).terms) y<(base.get i).rhs}
    else Set.univ
  let O : Set (RVec d) :=
    (⋂ j : Fin d,{y | -b'<y j} ∩ {y | y j<b'}) ∩ ⋂ i,g i
  have Oo : IsOpen O := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite (fun j=> (isOpen_lt continuous_const (continuous_apply j)).inter
        (isOpen_lt (continuous_apply j) continuous_const))
    · apply isOpen_iInter_of_finite
      intro i
      unfold g
      split
      · exact isOpen_lt (realDot_continuous _) continuous_const
      · exact isOpen_univ
  have OS : O⊆realClip base b' := by
    intro y Y
    refine ⟨?_,Set.mem_iInter.mpr (fun i=>?_ )⟩
    · intro j _
      have H := Set.mem_iInter.mp Y.1 j
      exact ⟨H.1.le,H.2.le⟩
    · have U := Set.mem_iInter.mp Y.2 i
      unfold g at U
      split at U
      · exact le_of_lt (show realDot (coeffOf d (base.get i).terms) y<(base.get i).rhs from U)
      · rename_i K
        push Not at K
        have H := (Set.mem_iInter.mp (rational_in_realClip W b B x X).2) i
        change realDot _ y≤_
        change realDot _ (fun j=>(x j:ℝ))≤_ at H
        simpa only [realDot,K,Int.cast_zero,zero_mul,Finset.sum_const_zero] using H
  refine ⟨fun j=>(x j:ℝ),interior_maximal OS Oo ?_⟩
  refine ⟨Set.mem_iInter.mpr (fun j=>?_ ),Set.mem_iInter.mpr (fun i=>?_ )⟩
  · have H := B (extendRat x) X j j.isLt
    rw [extendRat_fin] at H
    have Y : |(x j:ℝ)|≤(b:ℝ) := by exact_mod_cast H
    obtain ⟨C,D⟩ := abs_le.mp Y
    exact ⟨by dsimp [b']; linarith only [C],by dsimp [b']; linarith only [D]⟩
  · unfold g
    split
    · rename_i T
      have U := J i T
      change (∑ j,(coeffOf d (base.get i).terms j:ℚ)*x j)<_ at U
      change realDot _ (fun j=>(x j:ℝ))<_
      unfold realDot
      simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using (Rat.cast_lt (K:=ℝ)).mpr U
    · exact Set.mem_univ _

/-- The precise Euclidean result required, not declared as a Lean axiom. -/
def RealQuadraticFlatness (c : ℕ) : Prop :=
  ∀ d : ℕ,0<d → ∀ K : Set (RVec d),IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ z : Fin d→ℤ,(fun j=>(z j:ℝ))∉K) →
      ∃ a : Fin d→ℤ,(∃ i,a i≠0) ∧ ∀ x∈K, ∀ y∈K,
        |realDot a x-realDot a y|≤((c*d^2:ℕ):ℝ)

theorem rational_flatness_of_real (c : ℕ) (F : RealQuadraticFlatness c) : UniformFlatness c := by
  intro n base W B L N
  obtain ⟨b,_,H⟩ := B
  let K := realClip (d:=n+1) base ((b:ℝ)+1)
  obtain ⟨a,A,U⟩ := F (n+1) (Nat.succ_pos _) K (realClip_compact _ _) (realClip_convex _ _)
    (realClip_interior W b H L) (realClip_lattice_free W N _)
  refine ⟨a,A,fun v w V W'=>?_⟩
  have projected (z : ℕ→ℚ) (Z : System z base) :
      System (extendRat (fun i : Fin (n+1)=>z i)) base := by
    intro r R
    have A := Z r R
    change lin z r.terms≤_ at A
    change lin (extendRat (fun i : Fin (n+1)=>z i)) r.terms≤_
    rw [sparse_lin _ (W _ R)] at A ⊢
    simpa only [extendRat_fin] using A
  have J := U _ (rational_in_realClip W b H _ (projected v V)) _
    (rational_in_realClip W b H _ (projected w W'))
  unfold realDot at J
  unfold qdotN castNormal
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast] using J

#print axioms rational_flatness_of_real
end BurningVerified.Symbolic.Refute.Transport
