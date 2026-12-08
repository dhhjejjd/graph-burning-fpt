import ActualPlanHeight
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
open scoped BigOperators
set_option maxHeartbeats 4600000
namespace BurningVerified.Symbolic.Refute.Transport

def PositiveSpan {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V] (v : ι→V) (b : V)
    (s : Finset ι) (x : ι→ℚ) : Prop :=
  (∀ i∈s,0<x i) ∧ ∑ i∈s,x i • v i=b

theorem positiveSpan_contract {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : ι→V) (b : V) (s : Finset ι) (x g : ι→ℚ)
    (H : PositiveSpan v b s x)
    (G : ∑ i∈s,g i • v i=0) (P : ∃ i∈s,0<g i) :
    ∃ t⊆s,∃ y,t.card<s.card ∧ PositiveSpan v b t y := by
  let filter := s.filter (fun i=>0<g i)
  have F : filter.Nonempty := by
    obtain ⟨i,I,J⟩ := P
    exact ⟨i,Finset.mem_filter.mpr ⟨I,J⟩⟩
  obtain ⟨j,J,L⟩ := Finset.exists_min_image filter (fun i=>x i/g i) F
  have J' := Finset.mem_filter.mp J
  let t0 := x j/g j
  have T : 0<t0 := div_pos (H.1 j J'.1) J'.2
  let y := fun i=>x i-t0*g i
  have W (i : ι) (I : i∈s) : 0≤y i := by
    by_cases D : 0<g i
    · have M := (le_div_iff₀ D).mp (L i (Finset.mem_filter.mpr ⟨I,D⟩))
      exact sub_nonneg.mpr M
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos T.le (le_of_not_gt D)).trans (H.1 i I).le)
  have Y : y j=0 := by
    unfold y t0
    rw [div_mul_cancel₀ _ J'.2.ne',sub_self]
  let t := s.filter (fun i=>0<y i)
  have U : t⊆s := Finset.filter_subset _ _
  have C : t.card<s.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨U,fun E=>by have B := Finset.mem_filter.mp (E.symm ▸ J'.1 : j∈t);simp [Y] at B⟩)
  refine ⟨t,U,y,C,fun i I=>(Finset.mem_filter.mp I).2,?_⟩
  have X : ∑ i∈s,y i • v i=b := by
    dsimp [y]
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,H.2,G,smul_zero,sub_zero]
  rw [← X]
  apply Finset.sum_subset U
  intro i I K
  have D : ¬0<y i := fun Q=>K (Finset.mem_filter.mpr ⟨I,Q⟩)
  rw [le_antisymm (le_of_not_gt D) (W i I),zero_smul]

theorem positiveSpan_independent_minimal {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : ι→V) (b : V) (s : Finset ι) (x : ι→ℚ)
    (H : PositiveSpan v b s x)
    (minimal : ∀ t y, PositiveSpan v b t y → s.card≤t.card) :
    LinearIndependent ℚ (fun i : s=>v i.val) := by
  classical
  by_contra E
  obtain ⟨g,G,j,J⟩ := Fintype.not_linearIndependent_iff.mp E
  let f : ι→ℚ := fun i=>if K : i∈s then g ⟨i,K⟩ else 0
  have F (i : s) : f i.val=g i := by simp [f,i.property]
  have Z : ∑ i∈s,f i • v i=0 := by
    rw [← Finset.sum_finset_coe]
    convert G using 1
    exact Finset.sum_congr rfl (fun i _=>by rw [F])
  have Step (u : ι→ℚ) (C : ∑ i∈s,u i • v i=0) (P : ∃ i∈s,0<u i) : False := by
    obtain ⟨t,_,y,L,R⟩ := positiveSpan_contract v b s x u H C P
    exact (not_lt_of_ge (minimal t y R)) L
  rcases lt_or_gt_of_ne J with J|J
  · apply Step (-f)
    · simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,Z,neg_zero]
    · exact ⟨j.val,j.prop,by simp only [Pi.neg_apply,F]; linarith⟩
  · exact Step f Z ⟨j.val,j.prop,by rwa [F]⟩

theorem exists_posSpan_independent {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : ι→V) (b : V) (H : ∃ s x,PositiveSpan v b s x) :
    ∃ s x,PositiveSpan v b s x ∧ LinearIndependent ℚ (fun i : s=>v i.val) := by
  classical
  have M : ∃ n,∃ s x, s.card=n ∧ PositiveSpan v b s x := by
    obtain ⟨s,x,P⟩ := H
    exact ⟨s.card,s,x,rfl,P⟩
  obtain ⟨s,x,R,P⟩ := Nat.find_spec M
  refine ⟨s,x,P,positiveSpan_independent_minimal _ _ _ _ P ?_⟩
  intro t y Y
  rw [R]
  exact Nat.find_min' M ⟨t,y,rfl,Y⟩

theorem exists_posSpan_sparse {ι : Type*} (v : ι→Fin d→ℚ) (b : Fin d→ℚ)
    (H : ∃ s x, PositiveSpan v b s x) :
    ∃ s x, s.card≤d ∧ PositiveSpan v b s x ∧ LinearIndependent ℚ (fun i : s=>v i.val) := by
  classical
  obtain ⟨s,x,H,L⟩ := exists_posSpan_independent v b H
  refine ⟨s,x,?_,H,L⟩
  have Q := LinearIndependent.fintype_card_le_finrank L
  rwa [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at Q

#print axioms exists_posSpan_sparse
end BurningVerified.Symbolic.Refute.Transport
