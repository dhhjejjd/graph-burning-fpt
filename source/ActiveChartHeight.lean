import ChartCramer
open scoped BigOperators
set_option maxHeartbeats 5300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def activeMat {d : ℕ} {base : List Row} (select : Fin d→Fin base.length) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j=>coeffOf d (base.get (select i)).terms j

def ActivePoint {d : ℕ} (base : List Row) (x : QVec d) : Prop :=
  ∃ select : Fin d→Fin base.length,(activeMat select).det≠0 ∧
    ∀ i, Holds (extendRat x) (base.get (select i)) ∧
      (lin (extendRat x) (base.get (select i)).terms)=(base.get (select i)).rhs

theorem activePoint_height {d : ℕ} (base : List Row) (x : QVec d) (h : ℕ)
    (S : wellScoped d base) (B : matrixHeight ⟨d,base⟩ h)
    (H : ActivePoint base x) : ∀ i,rationalHeight (determinantHeight d h) (x i) := by
  obtain ⟨sel,N,E⟩ := H
  let M := activeMat sel
  let b : Fin d→ℤ := fun i=>(base.get (sel i)).rhs
  have R (i : Fin d) : base.get (sel i)∈base := List.get_mem _ _
  have T (i : Fin d) : (∑ j,(M i j:ℚ)*x j)=(b i:ℚ) := by
    have J := (E i).2
    rw [sparse_lin _ (S _ (R i))] at J
    unfold qform at J
    simp only [extendRat_fin] at J
    exact J
  exact cramer_height M b x N T (fun i j=>(B _ (R i)).2 j) (fun i=>(B _ (R i)).1)

theorem activeChart_data {d : ℕ} (base : List Row) (C : AffineBoxUse d) (h : ℕ)
    (S : wellScoped d base) (B : matrixHeight ⟨d,base⟩ h)
    (I : checkInverse C.generators C.inverse=true)
    (H : ∀ j,ActivePoint base (chartPoints C j)) :
    (∀ i, |C.origin i|≤((2^(determinantHeight d h):ℕ):ℚ)) ∧
      ∀ i j, |C.inverse i j|≤((2^(determinantHeight d (chartIntHeight d (determinantHeight d h))):ℕ):ℚ) := by
  have V := fun j=>activePoint_height base (chartPoints C j) h S B (H j)
  exact ⟨fun i=>rationalHeight_abs (V 0 i),fun i j=>rationalHeight_abs (chartInverse_height C I V j i)⟩

def vertexFactor (d : ℕ) := d*(d+1)
def chartFactor (d : ℕ) := vertexFactor d*(d*(d+1)+1)+1
def inverseFactor (d : ℕ) := d*(d+chartFactor d)
def levelFactor (c d : ℕ) := 2*d+inverseFactor d+vertexFactor d+2*(c+2*d)+2

theorem level_height_arithmetic (c d h : ℕ) :
    2*d+determinantHeight d (chartIntHeight d (determinantHeight d h))+
      determinantHeight d h+2*(c+2*d)+2≤levelFactor c d*(h+1) := by
  have J : 1≤h+1 := by omega
  have V : determinantHeight d h≤vertexFactor d*(h+1) := by
    unfold determinantHeight vertexFactor
    calc
      _ ≤ d*((d+1)*(h+1)) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le (d*h)])
      _ = _ := by ring
  have A : chartIntHeight d (determinantHeight d h)≤chartFactor d*(h+1) := by
    unfold chartIntHeight chartFactor
    have F := Nat.mul_le_mul_right (d*(d+1)+1) V
    nlinarith only [F,J]
  have X : determinantHeight d (chartIntHeight d (determinantHeight d h))≤ inverseFactor d*(h+1) := by
    change d*(d+chartIntHeight d (determinantHeight d h))≤d*(d+chartFactor d)*(h+1)
    have D := Nat.mul_le_mul_left d A
    have E := Nat.mul_le_mul_left (d*d) J
    nlinarith only [D,E]
  unfold levelFactor
  have R := Nat.mul_le_mul_left (2*d+2*(c+2*d)+2) J
  nlinarith only [X,V,R]

theorem fullPlan_height_from_active {n h c : ℕ} (base : List Row) (C : AffineBoxUse (n+1))
    (oracle : Numbered→Option (List ℤ)) (P : SplitPlan n)
    (S : wellScoped (n+1) base) (B : matrixHeight ⟨n+1,base⟩ h)
    (H : ∀ j,ActivePoint base (chartPoints C j))
    (E : fullPlan base C (c*(n+1)^2) oracle=some P) :
    (∀ i,fitsHeight (levelFactor c (n+1)*(h+1)) (P.dir i)) ∧
    ∀ k<P.levels,fitsHeight (levelFactor c (n+1)*(h+1)) (P.lo+(k:ℤ)) := by
  let d := n+1
  have Y := E
  unfold fullPlan at Y
  have J : checkSimplexBox base C=true := by
    split at Y
    · assumption
    · contradiction
  simp only [checkSimplexBox,checkAffineBox,Bool.and_eq_true] at J
  obtain ⟨U,V⟩ := activeChart_data base C h S B J.1.1.2.1 H
  have Q : c*d^2≤2^(c+2*d) := by
    have P1 : c≤(2:ℕ)^c := (Nat.le_succ _).trans (pow2_covers_succ _)
    have P2 : d≤(2:ℕ)^d := (Nat.le_succ _).trans (pow2_covers_succ _)
    calc
      _ ≤ 2^c*(2^d)^2 := Nat.mul_le_mul P1 (Nat.pow_le_pow_left P2 _)
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm d 2]
  obtain ⟨F,G⟩ := fullPlan_data_height base C _ oracle P _ _ (c+2*d) E V U Q
  have Z := level_height_arithmetic c d h
  refine ⟨fun i=>fitsHeight_mono ?_ (F i),fun k K=>fitsHeight_mono Z (G k K)⟩
  apply le_trans _ Z
  dsimp [d]
  omega

#print axioms fullPlan_height_from_active
end BurningVerified.Symbolic.Refute.Transport
