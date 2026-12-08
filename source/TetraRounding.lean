import TetraPlacement
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport ReducedScan

def centerThree : Q3 := (1/5,1/5,1/5)

def evaluations (U : Basis3) (x : Q3) : Q3 :=
  (dotQ (rat3 U.u) x,dotQ (rat3 U.v) x,dotQ (rat3 U.w) x)

def round3 (x : Q3) : Z3 := (roundRat x.1,roundRat x.2.1,roundRat x.2.2)

def roundedModel3 (T : Tet) (U : Basis3) : Z3 :=
  U.transpose.coord (round3 (evaluations U (tetPlace T centerThree)))

theorem placeShift (T : Tet) (w z a : Q3) :
    dotQ a (tetPlace T (add3 w z))=dotQ a (tetPlace T w)+dotQ (transposeT T a) z := by
  rw [tetPlace_objective,tetPlace_objective]
  unfold add3 dotQ
  ring

theorem roundedModel3_feas (rs : List QRow) (T : Tet) (U : Basis3) (V : U.Unimodular)
    (P : Feas rs T.p₀) (Q : Feas rs T.p₁) (R : Feas rs T.p₂) (S : Feas rs T.p₃)
    (H : (measuredGram T U).metric.Reduced) (K : 2575≤16*(measuredGram T U).metric.g₁) :
    Feas rs (rat3 (roundedModel3 T U)) := by
  let G := measuredGram T U
  let x := tetPlace T centerThree
  let t := round3 (evaluations U x)
  let e := subQ (rat3 t) (evaluations U x)
  let v := correction3 G e
  let y := tetPlace T (add3 centerThree v)
  have E : |e.1|≤1/2 ∧ |e.2.1|≤1/2 ∧ |e.2.2|≤1/2 :=
    ⟨dot_rounded _,dot_rounded _,dot_rounded _⟩
  have D := inverseEnergy_small G.metric H e E K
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

def tripleList (z : Z3) : List ℤ := [z.1,z.2.1,z.2.2]

theorem original_check_of_rat3 (base : List Row) (W : wellScoped 3 base) (z : Z3)
    (Z : Feas (base.map rowData) (rat3 z)) :
    Symbolic.check ⟨3,base⟩ (tripleList z)=true := by
  let xs := tripleList z
  have E : pack (fun i=>(modelVal xs i:ℚ))=rat3 z := rfl
  have M := (pack_exact base W (fun i=>(modelVal xs i:ℚ))).mp (E.symm ▸ Z)
  refine (Symbolic.check_iff ⟨3,base⟩ xs).mpr ⟨rfl,?_⟩
  intro r R
  have J := M r R
  unfold Holds at J
  rw [Transport.lin_int] at J
  change dot (modelVal xs) r.terms≤r.rhs
  exact_mod_cast J

theorem tetra_rounding_model (base : List Row) (W : wellScoped 3 base)
    (U : Basis3) (V : U.Unimodular)
    (T : Tet) (H : T=bestTet (vertices (base.map rowData))) (P : 0<T.score)
    (R : (measuredGram T U).metric.Reduced) (K : 2575≤16*(measuredGram T U).metric.g₁) :
    Symbolic.check ⟨3,base⟩ (tripleList (roundedModel3 T U))=true := by
  subst T
  obtain ⟨A,B,C,D⟩ := bestTet_vertices _ P
  exact original_check_of_rat3 base W _ (roundedModel3_feas _ _ U V
    (vertex_admissible _ _ A) (vertex_admissible _ _ B) (vertex_admissible _ _ C)
    (vertex_admissible _ _ D) R K)

#print axioms tetra_rounding_model
end BurningVerified.Symbolic.Refute.Spatial
