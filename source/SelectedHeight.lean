import PlannerExist
import FullTail
set_option maxHeartbeats 5800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

noncomputable def selectedPlan (c : ℕ) : PlanOracle :=
  plannerWith c properTight properChart exactAuxSelect

theorem selectedPlan_height (c n h : ℕ) (base : List Row) (P : SplitPlan n)
    (H : matrixHeight ⟨n+1,base⟩ h) (E : selectedPlan c n base=some P) :
    let k := (levelFactor c (n+1)+1)*(h+1)
    (∀ i,fitsHeight k (P.dir i)) ∧
    (∀ j<P.levels,fitsHeight k (P.lo+(j:ℤ))) ∧ fitsHeight k (P.lo-1) := by
  classical
  unfold selectedPlan plannerWith at E
  split at E
  · rename_i Q K
    have J := Option.some.inj E
    subst Q
    obtain ⟨D,Y,Z⟩ := Option.bind_eq_some_iff.mp K
    unfold properTight at Y
    split at Y
    · rename_i T
      have R := Option.some.inj Y
      subst D
      obtain ⟨U,V,W⟩ := original_tight_height base _ P H (Classical.choose_spec T).1 Z
      have A : h+1≤(levelFactor c (n+1)+1)*(h+1) := by
        exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ (by omega))
      exact ⟨fun i=>fitsHeight_mono ((Nat.le_succ _).trans A) (U i),
        fun j J=>fitsHeight_mono A (V j J),fitsHeight_mono A W⟩
    · contradiction
  · obtain ⟨C,Y,Z⟩ := Option.bind_eq_some_iff.mp E
    unfold properChart at Y
    split at Y
    · rename_i T
      have R := Option.some.inj Y
      subst C
      obtain ⟨A,V⟩ := Classical.choose_spec T
      have W : wellScoped (n+1) base := by
        simp only [checkSimplexBox,Bool.and_eq_true] at A
        exact (scoped_exact _ _).mp A.1.1.1
      exact fullPlan_height_with_guard base _ exactAuxSelect P W H V Z
    · contradiction

theorem levelFactor_mono (c : ℕ) {d e : ℕ} (H : d≤e) : levelFactor c d≤levelFactor c e := by
  unfold levelFactor inverseFactor chartFactor vertexFactor
  gcongr

def selectedHeightFactor (c D : ℕ) := levelFactor c D+1
def selectedGlobalHeight (c h D : ℕ) := rootTraceHeight (selectedHeightFactor c D) h D

theorem selected_height_trace (c h : ℕ) (A B : Numbered)
    (R : matrixHeight A h) {t : ℕ} (T : SliceTrace (selectedPlan c) t A B) :
    ∃ g,matrixHeight B g ∧
      g+1≤(((selectedHeightFactor c A.width+2)*(A.width+1))^t)*(h+1) := by
  induction T with
  | root A => exact ⟨h,R,by simp⟩
  | @step t root n base P B Tr V M ih =>
    obtain ⟨g,H,J⟩ := ih R
    let k := selectedHeightFactor c root.width
    have K : 1≤k := by unfold k selectedHeightFactor; omega
    have L : n+1≤root.width := Tr.width_le
    have S : (levelFactor c (n+1)+1)*(g+1)≤k*(g+1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (levelFactor_mono c L) _)
    obtain ⟨U,F,_⟩ := selectedPlan_height c n g base P H V
    obtain ⟨b,HB,X⟩ := slice_height_local k n g K base P H
      (fun i=>fitsHeight_mono S (U i)) (fun j J=>fitsHeight_mono S (F j J)) B M
    refine ⟨b,HB,X.trans ?_⟩
    have LL : n+2≤root.width+1 := by omega
    calc
      _ ≤ (k+2)*(root.width+1)*(g+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k+2) LL)
      _ ≤ (k+2)*(root.width+1)*((((k+2)*(root.width+1))^t)*(h+1)) :=
        Nat.mul_le_mul_left _ J
      _ = _ := by rw [Nat.pow_succ']; ring

theorem selected_trace_matrix_and_payload (c h : ℕ) (A : Numbered)
    (R : matrixHeight A h) :
    (∀ t B, SliceTrace (selectedPlan c) t A B → matrixHeight B (selectedGlobalHeight c h A.width)) ∧
    TracePayloadReady (selectedPlan c) A (selectedGlobalHeight c h A.width) := by
  let d := A.width
  let k := selectedHeightFactor c d
  have K : 1≤k := by unfold k selectedHeightFactor; omega
  have G (t : ℕ) (B : Numbered) (T : SliceTrace (selectedPlan c) t A B) :
      ∃ g,matrixHeight B g ∧ k*(g+1)≤selectedGlobalHeight c h d := by
    obtain ⟨g,H,J⟩ := selected_height_trace c h A B R T
    have N : t≤d := by have E := T.depth_add_width; omega
    have P : (((k+2)*(d+1))^t)≤(((k+2)*(d+1))^d) := Nat.pow_le_pow_right (by positivity) N
    refine ⟨g,H,?_⟩
    unfold selectedGlobalHeight rootTraceHeight
    change _≤k * _ * _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left k (J.trans (Nat.mul_le_mul_right _ P))
  constructor
  · intro t B T
    obtain ⟨g,H,J⟩ := G t B T
    have Q : g≤k*(g+1) := (Nat.le_succ _).trans (by simpa using Nat.mul_le_mul_right (g+1) K)
    exact matrixHeight_mono (Q.trans J) H
  · intro t n base P T E
    obtain ⟨g,H,J⟩ := G t _ T
    obtain ⟨U,V,L⟩ := selectedPlan_height c n g base P H E
    have C : n+1≤d := T.width_le
    have S : (levelFactor c (n+1)+1)*(g+1)≤k*(g+1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (levelFactor_mono c C) _)
    have Q : g≤k*(g+1) := (Nat.le_succ _).trans (by simpa using Nat.mul_le_mul_right (g+1) K)
    exact ⟨matrixHeight_mono (Q.trans J) H,fun i=>fitsHeight_mono (S.trans J) (U i),
      fun j B=>fitsHeight_mono (S.trans J) (V j B),fitsHeight_mono (S.trans J) L⟩

#print axioms selected_trace_matrix_and_payload
end BurningVerified.Symbolic.Refute.Transport
