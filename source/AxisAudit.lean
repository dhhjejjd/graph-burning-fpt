import DimShape
import GraphDimRefute
import DirectionSmoke
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem halfAxis_eval (b : ℕ) (v : ℕ→ℚ) :
    lin v (denseTerms (firstAxis 1 (halfMatrix b).rows))=v 0 := by
  have E : denseTerms (firstAxis 1 (halfMatrix b).rows)=[(0,1),(1,0)] := rfl
  simp [lin,E]

theorem halfEq (b : ℕ) (v : ℕ→ℚ) (V : System v (halfMatrix b).rows) :
    v 0-v 1=1/2 := by
  have X := V (⟨[(0,2),(1,-2)],1⟩ : Row) (by simp [halfMatrix,addBox])
  have Y := V (⟨[(0,-2),(1,2)],-1⟩ : Row) (by simp [halfMatrix,addBox])
  norm_num [Holds,lin] at X Y
  linarith

theorem halfAxis_image (b : ℕ) (B : 1≤b) (x : ℚ) :
    (∃ v,System v (halfMatrix b).rows ∧ v 0=x) ↔ -(b:ℚ)+1/2≤x ∧ x≤b := by
  have W : (1:ℚ)≤b := by exact_mod_cast B
  constructor
  · rintro ⟨v,V,rfl⟩
    have E := halfEq b v V
    have L := V (lowerRow 1 (-(b:ℤ))) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨1,by decide,by simp⟩))
    have U := V (upperRow 0 (b:ℤ)) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨0,by decide,by simp⟩))
    norm_num [Holds,lin,lowerRow,upperRow] at L U
    exact ⟨by linarith,U⟩
  · rintro ⟨L,U⟩
    let v : ℕ→ℚ := fun i=>if i=0 then x else x-1/2
    refine ⟨v,?_,by simp [v]⟩
    intro r R
    simp only [halfMatrix,addBox,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at R
    rcases R with (rfl|rfl)|R
    · (norm_num [Holds,lin,v]; linarith)
    · (norm_num [Holds,lin,v]; linarith)
    · unfold boxRows at R
      obtain ⟨j,J,U'⟩ := List.mem_flatMap.mp R
      rcases List.mem_cons.mp U' with rfl|R
      · simp [Holds,lin,lowerRow,v]
        split <;> linarith
      · obtain rfl := List.mem_singleton.mp R
        simp [Holds,lin,upperRow,v]
        split <;> linarith

theorem halfAxis_levels (b : ℕ) (B : 1≤b) :
    let D := directionBand (halfMatrix b) (denseTerms (firstAxis 1 (halfMatrix b).rows))
    D.empty=false ∧ D.finiteLevels=some (1-(b:ℤ),(b:ℤ)) := by
  let a := firstAxis 1 (halfMatrix b).rows
  let D := directionBand (halfMatrix b) (denseTerms a)
  have T : ∀ x,D.Contains x ↔ -(b:ℚ)+1/2≤x ∧ x≤b := by
    intro x
    rw [show D=directionBand (halfMatrix b) (denseTerms a) from rfl,
      directionBand_exact _ _ (half_scope b) (dense_scope a)]
    simp only [a,halfAxis_eval]
    exact halfAxis_image b B x
  have P : D.empty=false := by
    have Q : D.Contains 0 := (T _).mpr (by
      have W : (1:ℚ)≤b := by exact_mod_cast B
      constructor <;> linarith)
    cases E : D.empty
    · rfl
    · exact (((RationalBand.empty_exact D).mp E) ⟨0,Q⟩).elim
  have F : BoundedRelaxation (halfMatrix b) := rational_addBox _ _
  obtain ⟨lo,hi,E⟩ := bounded_finiteLevels (halfMatrix b) _ F (half_scope b)
    (dense_scope a) P
  have K := D.finiteLevels_exact lo hi E (D.consistent P)
  have Q (z : ℤ) : lo≤z ∧ z≤hi ↔ 1-(b:ℤ)≤z ∧ z≤(b:ℤ) := by
    rw [← K,T]
    constructor
    · rintro ⟨L,U⟩
      constructor
      · have G : (-(b:ℚ))<(z:ℚ) := by linarith
        have J : -(b:ℤ)<z := by exact_mod_cast G
        omega
      · exact_mod_cast U
    · rintro ⟨L,U⟩
      have G : (1:ℚ)-(b:ℚ)≤(z:ℚ) := by exact_mod_cast L
      exact ⟨by linarith,by exact_mod_cast U⟩
  have bpos : (1:ℤ)≤b := by exact_mod_cast B
  have X := (Q (1-(b:ℤ))).mpr ⟨le_rfl,by omega⟩
  have Y := (Q (b:ℤ)).mpr ⟨by omega,le_rfl⟩
  have Z : lo≤hi := X.1.trans X.2
  have L := (Q lo).mp ⟨le_rfl,Z⟩
  have U := (Q hi).mp ⟨Z,le_rfl⟩
  exact ⟨P,by rwa [show lo=1-(b:ℤ) by omega,show hi=(b:ℤ) by omega] at E⟩

theorem half_no_integer (b : ℕ) : ¬∃ xs,check (halfMatrix b) xs=true := by
  rintro ⟨xs,X⟩
  have E := halfEq b _ (check_rational_model (halfMatrix b) xs X)
  have K : (2:ℚ)*((modelVal xs 0:ℚ)-(modelVal xs 1:ℚ))=1 := by linarith
  have N : (2:ℤ)*(modelVal xs 0-modelVal xs 1)=1 := by exact_mod_cast K
  omega

/-- The default first-axis policy has arbitrarily large proof trees in
    fixed dimension; this is not a lower bound for arbitrary directions. -/
theorem halfAxis_leaves (b : ℕ) (B : 1≤b) (p : Proof) (H : dimensionalProof (halfMatrix b)=some p) :
    2*b+2≤(proofShape p).leaves := by
  let a := firstAxis 1 (halfMatrix b).rows
  let rows := (halfMatrix b).rows
  let solve : Numbered→Option Proof := fun c=>proveDim firstAxis 1 c.rows
  change exactBandProof solve a rows=some p at H
  obtain ⟨F,E⟩ := halfAxis_levels b B
  have Guard : (scopeCheck 2 rows && decide (Lattice.divisor a=1))=true := by
    have W := (scoped_exact _ _).mpr (half_scope b)
    change scopeCheck 2 rows=true at W
    simp [W,a,firstAxis_primitive]
  have V : windowWith solve a rows (1-(b:ℤ)) (windowCount (1-(b:ℤ)) (b:ℤ))=some p := by
    change (directionBand ⟨2,rows⟩ (denseTerms a)).empty=false at F
    change (directionBand ⟨2,rows⟩ (denseTerms a)).finiteLevels=some (1-(b:ℤ),(b:ℤ)) at E
    simpa [exactBandProof,Guard,F,E] using H
  have Q := windowWith_leaves solve a rows (1-(b:ℤ)) _ p V
  have D : windowCount (1-(b:ℤ)) (b:ℤ)=2*b := by
    unfold windowCount
    omega
  rwa [D] at Q

theorem halfAxis_exists (b : ℕ) : ∃ p,dimensionalProof (halfMatrix b)=some p :=
  (dimensionalProof_exact _ (half_scope b) (rational_addBox _ _)).mpr (half_no_integer b)

#print axioms halfAxis_levels
#print axioms halfAxis_leaves
#print axioms halfAxis_exists
end BurningVerified.Symbolic.Refute.Transport
