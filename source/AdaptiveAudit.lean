import HullObstruction
import TightDetect
import AxisAudit
set_option maxHeartbeats 1900000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem half_adaptive_three (b : ℕ) (B : 1≤b) :
    ∃ p,adaptiveProof (halfMatrix b)=some p ∧ checkNumbered (halfMatrix b) p=true ∧
      (proofShape p).nodes=3 ∧ (proofShape p).leaves=2 := by
  let r : Row := ⟨[(0,2),(1,-2)],1⟩
  let a := primitiveNormal (coeffOf 2 r.terms)
  have Q : divisor (coeffOf 2 r.terms)=2 := by decide
  have I : coeffOf 2 r.terms (0:Fin 2)≠0 := by decide
  have R : r∈(halfMatrix b).rows := by simp [halfMatrix,addBox,r]
  obtain ⟨v,V,_⟩ := (halfAxis_image b B 0).mpr
    (by have C : (1:ℚ)≤b := by exact_mod_cast B
        constructor <;> linarith)
  apply adaptive_proof_fractional_three (halfMatrix b).rows (half_scope b) ⟨v,V⟩
    (rational_addBox _ _)
  refine ⟨a,List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨r,R,rowCandidate_some 1 r 0 I⟩)),1/2,?_,?_⟩
  · intro k E
    have N : (2:ℚ)*(k:ℚ)=1 := by linarith
    have C : (2:ℤ)*k=1 := by exact_mod_cast N
    omega
  · intro w W
    have E := normalized_row (n:=1) r w (half_scope b r R)
    rw [Q,Nat.cast_ofNat] at E
    have T := halfEq b w W
    have J : lin w r.terms=2*(w 0-w 1) := by norm_num [r,lin]; ring
    rw [J] at E
    change lin w (denseTerms a)=1/2
    change 2*(w 0-w 1)=2*lin w (denseTerms a) at E
    linarith only [E,T]

def chainEq1 : Row := ⟨[(0,1),(1,1)],0⟩
def chainEq2 : Row := ⟨[(0,1),(1,-1),(2,2)],1⟩

def chainMatrix (b : ℕ) : Numbered :=
  addBox ⟨3,[chainEq1,negRow chainEq1,chainEq2,negRow chainEq2]⟩ (fun _=>b)

theorem opposite_tight (base : List Row) (r : Row)
    (R : r∈base) (N : negRow r∈base) : Tight base r := by
  intro v V
  have X := V r R
  have Y := V (negRow r) N
  unfold Holds at X Y
  simp [negRow,lin_scale] at Y
  linarith

theorem chainScope (b : ℕ) : wellScoped (chainMatrix b).width (chainMatrix b).rows := by
  apply scoped_addBox
  intro r R t T
  simp only [List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl|rfl <;>
    simp [chainEq1,chainEq2,negRow,scale] at T <;> aesop

def chainPoint (i : ℕ) : ℚ := if i=2 then 1/2 else 0

theorem chainFeasible (b : ℕ) (B : 1≤b) : RationalFeasible (chainMatrix b).rows := by
  refine ⟨chainPoint,?_⟩
  intro r R
  have N : (1:ℚ)≤b := by exact_mod_cast B
  simp only [chainMatrix,addBox,List.mem_append] at R
  rcases R with R|R
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at R
    rcases R with rfl|rfl|rfl|rfl <;>
      norm_num [Holds,lin,chainEq1,chainEq2,negRow,chainPoint,scale]
  · unfold boxRows at R
    obtain ⟨j,J,U⟩ := List.mem_flatMap.mp R
    simp only [List.mem_cons,List.not_mem_nil,or_false] at U
    rcases U with rfl|rfl <;>
      norm_num [Holds,lin,lowerRow,upperRow,chainPoint] <;> split <;> linarith

theorem chainHullFree (b : ℕ) : HullIntegerFree (chainMatrix b).rows := by
  rintro ⟨z,Z⟩
  have R : chainEq1∈(chainMatrix b).rows := by simp [chainMatrix,addBox]
  have S : negRow chainEq1∈(chainMatrix b).rows := by simp [chainMatrix,addBox]
  have T : chainEq2∈(chainMatrix b).rows := by simp [chainMatrix,addBox]
  have U : negRow chainEq2∈(chainMatrix b).rows := by simp [chainMatrix,addBox]
  have A := Z chainEq1 R (opposite_tight _ _ R S)
  have C := Z chainEq2 T (opposite_tight _ _ T U)
  rw [lin_int] at A C
  have P : z 0+z 1=0 := by exact_mod_cast (by simpa [chainEq1,dot] using A : ((z 0+z 1:ℤ):ℚ)=0)
  have Q : z 0-z 1+2*z 2=1 := by
    have K : (z 0:ℚ)-(z 1:ℚ)+2*(z 2:ℚ)=1 := by
      norm_num [chainEq2,dot,sub_eq_add_neg] at C ⊢
      linarith only [C]
    exact_mod_cast K
  omega

theorem chainCertified (b : ℕ) (B : 1≤b) :
    ∃ p,adaptiveProof (chainMatrix b)=some p ∧ checkNumbered (chainMatrix b) p=true ∧
      (proofShape p).nodes≤57 ∧ (proofShape p).leaves≤6 := by
  simpa [chainMatrix,addBox,boxRows] using
    adaptive_hull_proof (chainMatrix b) (chainScope b) (chainFeasible b B)
      (rational_addBox _ _) (chainHullFree b)

#print axioms half_adaptive_three
#print axioms chainCertified
end BurningVerified.Symbolic.Refute.Transport
