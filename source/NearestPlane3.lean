import LLLTotal3
set_option maxHeartbeats 2700000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan Fourier Transport

/-- Round in triangular order, absorbing each earlier error before choosing
    the next integer. The orthogonal coordinates then have error at most 1/2
    individually, not 1/2, 3/4, and 9/8 as with simultaneous rounding. -/
def roundAdjusted (m : Metric3) (x : Q3) : Z3 :=
  let u := roundRat x.1
  let a := (u:ℚ)-x.1
  let target₂ := x.2.1+m.m₁₂*a
  let v := roundRat target₂
  let b := (v:ℚ)-target₂
  let w := roundRat (x.2.2+m.m₁₃*a+m.m₂₃*b)
  (u,v,w)

theorem roundAdjusted_error (m : Metric3) (x : Q3) :
    let z := inverseTransposed m (subQ (rat3 (roundAdjusted m x)) x)
    |z.1|≤1/2 ∧ |z.2.1|≤1/2 ∧ |z.2.2|≤1/2 := by
  let u := roundRat x.1
  let a := (u:ℚ)-x.1
  let s := x.2.1+m.m₁₂*a
  let v := roundRat s
  let b := (v:ℚ)-s
  let t := x.2.2+m.m₁₃*a+m.m₂₃*b
  let w := roundRat t
  change |a|≤1/2 ∧ |(v:ℚ)-x.2.1-m.m₁₂*a|≤1/2 ∧
    |(w:ℚ)-x.2.2-m.m₁₃*a-m.m₂₃*((v:ℚ)-x.2.1-m.m₁₂*a)|≤1/2
  have J : (v:ℚ)-x.2.1-m.m₁₂*a=b := by unfold b s; ring
  have K : (w:ℚ)-x.2.2-m.m₁₃*a-m.m₂₃*b=(w:ℚ)-t := by unfold t; ring
  rw [J,K]
  exact ⟨dot_rounded x.1,dot_rounded s,dot_rounded t⟩

theorem roundAdjusted_energy (m : Metric3) (M : m.Reduced) (x : Q3) :
    inverseEnergy m (subQ (rat3 (roundAdjusted m x)) x)≤7/(4*m.g₁) := by
  obtain ⟨P,Q,R⟩ := roundAdjusted_error m x
  obtain ⟨G,D,E,_,_,_⟩ := M
  let y := inverseTransposed m (subQ (rat3 (roundAdjusted m x)) x)
  have A := divide_energy_le y.1 m.g₁ m.g₁ 1 (1/2) G (by norm_num) (by simp) P
  have B := divide_energy_le y.2.1 m.g₁ m.g₂ 2 (1/2) G (by norm_num) D Q
  have C := divide_energy_le y.2.2 m.g₁ m.g₃ 4 (1/2) G (by norm_num) E R
  change y.1^2/m.g₁+y.2.1^2/m.g₂+y.2.2^2/m.g₃≤_
  calc
    _ ≤ 1*(1/2:ℚ)^2/m.g₁+2*(1/2:ℚ)^2/m.g₁+4*(1/2:ℚ)^2/m.g₁ :=
      add_le_add (add_le_add A B) C
    _ = _ := by
      rw [← add_div,← add_div,← div_div]
      norm_num

theorem roundAdjusted_small (m : Metric3) (M : m.Reduced) (x : Q3) (K : 175≤4*m.g₁) :
    inverseEnergy m (subQ (rat3 (roundAdjusted m x)) x)≤(1/5:ℚ)^2 := by
  have G : 0<m.g₁ := M.1
  refine (roundAdjusted_energy m M x).trans ?_
  apply (div_le_iff₀ (show 0<4*m.g₁ by positivity)).mpr
  nlinarith only [K]

def roundedAdjusted3 (T : Tet) (U : Basis3) : Z3 :=
  U.transpose.coord (roundAdjusted (measuredGram T U).metric (evaluations U (tetPlace T centerThree)))

theorem roundedAdjusted3_feas (rs : List QRow) (T : Tet) (U : Basis3) (V : U.Unimodular)
    (P : Feas rs T.p₀) (Q : Feas rs T.p₁) (R : Feas rs T.p₂) (S : Feas rs T.p₃)
    (H : (measuredGram T U).metric.Reduced) (K : 175≤4*(measuredGram T U).metric.g₁) :
    Feas rs (rat3 (roundedAdjusted3 T U)) := by
  let G := measuredGram T U
  let x := tetPlace T centerThree
  let t := roundAdjusted G.metric (evaluations U x)
  let e := subQ (rat3 t) (evaluations U x)
  let v := correction3 G e
  let y := tetPlace T (add3 centerThree v)
  have D := roundAdjusted_small G.metric H (evaluations U x) K
  have J : sqQ3 v=inverseEnergy G.metric e := correction3_energy _ _ _ e H
  obtain ⟨A,B,C,U'⟩ := smallEnergy_simplex v (J.symm ▸ D)
  have Y : Feas rs y := tetPlace_feasible rs T (add3 centerThree v) P Q R S A B C U'
  have ⟨L₁,L₂,L₃⟩ := correction3_dots (transposeT T (rat3 U.u)) (transposeT T (rat3 U.v))
    (transposeT T (rat3 U.w)) e H
  change dotQ (transposeT T (rat3 U.u)) v=e.1 at L₁
  change dotQ (transposeT T (rat3 U.v)) v=e.2.1 at L₂
  change dotQ (transposeT T (rat3 U.w)) v=e.2.2 at L₃
  have Dots : evaluations U y=rat3 t := by
    apply extQ
    · change dotQ (rat3 U.u) (tetPlace T (add3 centerThree v))=(t.1:ℚ)
      rw [placeShift,L₁]
      change dotQ (rat3 U.u) x+((t.1:ℚ)-dotQ (rat3 U.u) x)=(t.1:ℚ)
      ring
    · change dotQ (rat3 U.v) (tetPlace T (add3 centerThree v))=(t.2.1:ℚ)
      rw [placeShift,L₂]
      change dotQ (rat3 U.v) x+((t.2.1:ℚ)-dotQ (rat3 U.v) x)=(t.2.1:ℚ)
      ring
    · change dotQ (rat3 U.w) (tetPlace T (add3 centerThree v))=(t.2.2:ℚ)
      rw [placeShift,L₃]
      change dotQ (rat3 U.w) x+((t.2.2:ℚ)-dotQ (rat3 U.w) x)=(t.2.2:ℚ)
      ring
  let p := U.transpose.coord t
  have N : U.transpose.linear p=t := basis3_surjective _ (U.transpose_unimodular V) t
  have Vectors : evaluations U (rat3 p)=rat3 t := (transpose_dot_rat U p).symm.trans (congrArg rat3 N)
  have Eq := Dots.trans Vectors.symm
  have Same : y=rat3 p := equal_coordinates U V _ _
    (congrArg (fun w : Q3=>w.1) Eq) (congrArg (fun w : Q3=>w.2.1) Eq)
    (congrArg (fun w : Q3=>w.2.2) Eq)
  exact Same ▸ Y

theorem tetra_adjusted_model (base : List Row) (W : wellScoped 3 base)
    (U : Basis3) (V : U.Unimodular)
    (T : Tet) (H : T=bestTet (vertices (base.map rowData))) (P : 0<T.score)
    (R : (measuredGram T U).metric.Reduced) (K : 175≤4*(measuredGram T U).metric.g₁) :
    Symbolic.check ⟨3,base⟩ (tripleList (roundedAdjusted3 T U))=true := by
  subst T
  obtain ⟨A,B,C,D⟩ := bestTet_vertices _ P
  exact original_check_of_rat3 base W _ (roundedAdjusted3_feas _ _ U V
    (vertex_admissible _ _ A) (vertex_admissible _ _ B) (vertex_admissible _ _ C)
    (vertex_admissible _ _ D) R K)

#print axioms roundAdjusted_energy
#print axioms tetra_adjusted_model
end BurningVerified.Symbolic.Refute.Spatial
