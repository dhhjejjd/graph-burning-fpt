import WindowHeight
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def matrixHeight (A : Numbered) (h : ℕ) := ∀ r∈A.rows,rowHeight A.width h r

theorem matrixHeight_mono {M : Numbered} {h g : ℕ} (A : h≤g) (H : matrixHeight M h) :
    matrixHeight M g := fun _ R=>rowHeight_mono A (H _ R)

def PlanHeightReady (c : ℕ) (plan : PlanOracle) : Prop :=
  ∀ n base h P, plan n base=some P → matrixHeight ⟨n+1,base⟩ h →
    (∀ i,fitsHeight (c*(h+1)) (P.dir i)) ∧
      ∀ j<P.levels,fitsHeight (c*(h+1)) (P.lo+(j:ℤ))

inductive SliceTrace (plan : PlanOracle) : ℕ→Numbered→Numbered→Prop where
  | root (A) : SliceTrace plan 0 A A
  | step {t root} (n : ℕ) (base : List Row) (P : SplitPlan n) (B : Numbered) :
    SliceTrace plan t root ⟨n+1,base⟩ → plan n base=some P →
    B∈windowChildren P.dir base P.lo P.levels → SliceTrace plan (t+1) root B

theorem windowChild_width {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (size : ℕ) (B : Numbered) (H : B∈windowChildren a base lo size) : B.width=n := by
  induction size generalizing base lo with
  | zero => contradiction
  | succ size ih =>
    rcases List.mem_cons.mp H with rfl|H
    · rfl
    · exact ih _ _ H

theorem SliceTrace.width_le {plan : PlanOracle} {t : ℕ} {A B : Numbered}
    (H : SliceTrace plan t A B) : B.width≤A.width := by
  induction H with
  | root A => rfl
  | step n base P B T W K ih =>
    have J := windowChild_width P.dir base P.lo P.levels B K
    change n+1≤_ at ih
    omega

theorem slice_height_local (c n h : ℕ) (C : 1≤c) (base : List Row) (P : SplitPlan n)
    (H : matrixHeight ⟨n+1,base⟩ h)
    (A : ∀ i,fitsHeight (c*(h+1)) (P.dir i))
    (K : ∀ j<P.levels,fitsHeight (c*(h+1)) (P.lo+(j:ℤ)))
    (B : Numbered) (M : B∈windowChildren P.dir base P.lo P.levels) :
    ∃ g,matrixHeight B g ∧ g+1≤(c+2)*(n+2)*(h+1) := by
  let V := c*(h+1)
  have J : h≤V := by
    have X := Nat.mul_le_mul_right (h+1) C
    simp only [one_mul] at X
    exact (Nat.le_succ h).trans X
  have N := windowChild_width _ _ _ _ B M
  have T : matrixHeight B (sliceHeight n V V V) := by
    intro r R
    unfold matrixHeight at H
    rw [N]
    exact windowChildren_height _ _ _ _ V V V A
      (fun r R=>rowHeight_mono J (H r R)) K le_rfl le_rfl B M r R
  refine ⟨_,T,?_⟩
  change (n+1)+V+n*(V+1)+V+1+1≤(c+2)*(n+2)*(h+1)
  unfold V
  have X := Nat.mul_le_mul_left (2*(n+2)) (show 1≤h+1 by omega)
  nlinarith only [X]

theorem actual_trace_height (c : ℕ) (C : 1≤c) (plan : PlanOracle) (F : PlanHeightReady c plan)
    (h t : ℕ) (A B : Numbered) (H : matrixHeight A h) (Tr : SliceTrace plan t A B) :
    ∃ g,matrixHeight B g ∧ g+1≤(((c+2)*(A.width+1))^t)*(h+1) := by
  induction Tr with
  | root A => exact ⟨h,H,by simp⟩
  | @step t root n base P B Tr V M ih =>
    obtain ⟨j,J,U⟩ := ih H
    obtain ⟨W,K⟩ := F n base j P V J
    obtain ⟨g,G,Z⟩ := slice_height_local c n j C base P J W K B M
    refine ⟨g,G,Z.trans ?_⟩
    have L : n+2≤root.width+1 := by
      have X := Tr.width_le
      change n+1≤root.width at X
      omega
    calc
      _ ≤ (c+2)*(root.width+1)*(j+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (c+2) L)
      _ ≤ (c+2)*(root.width+1)*((((c+2)*(root.width+1))^t)*(h+1)) :=
        Nat.mul_le_mul_left _ U
      _ = _ := by rw [Nat.pow_succ']; ring

#print axioms slice_height_local
#print axioms actual_trace_height
end BurningVerified.Symbolic.Refute.Transport
