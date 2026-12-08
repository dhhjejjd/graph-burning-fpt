import WideCandidates
import HullObstruction
set_option maxHeartbeats 3500000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def uvRow (c d e : ℤ) : Row := ⟨[(0,c),(1,d-c)], e⟩

def skewTriangle (b : ℕ) : Numbered :=
  ⟨2,[uvRow (-(16*(b:ℤ))) 1 (-(4*(b:ℤ))),
      uvRow (4*(b:ℤ)) (-1) (b:ℤ),
      uvRow (8*(b:ℤ)) 1 (8*(b:ℤ))]⟩

theorem uvRow_eval (c d e : ℤ) (v : ℕ→ℚ) :
    lin v (uvRow c d e).terms=(c:ℚ)*(v 0-v 1)+(d:ℚ)*v 1 := by
  simp [uvRow,lin,Int.cast_sub]
  ring

theorem skew_scope (b : ℕ) : wellScoped (skewTriangle b).width (skewTriangle b).rows := by
  intro r R t T
  simp only [skewTriangle,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl <;>
    simp only [uvRow,List.mem_cons,List.not_mem_nil,or_false] at T <;>
    rcases T with rfl|rfl <;> norm_num [skewTriangle]

theorem skew_scoped (b : ℕ) : wellScoped 2 (skewTriangle b).rows := skew_scope b

theorem skew_ranges (b : ℕ) (B : 1≤b) (v : ℕ→ℚ) (V : System v (skewTriangle b).rows) :
    (1:ℚ)/4≤v 0-v 1 ∧ v 0-v 1≤(3:ℚ)/4 ∧ 0≤v 1 ∧ v 1≤6*(b:ℚ) := by
  let u := v 0-v 1
  let x : ℚ := b
  have pos : 0<x := by
    dsimp [x]
    exact_mod_cast (show 0<b by omega)
  have L := V (uvRow (-(16*(b:ℤ))) 1 (-(4*(b:ℤ)))) (by simp [skewTriangle])
  have M := V (uvRow (4*(b:ℤ)) (-1) (b:ℤ)) (by simp [skewTriangle])
  have R := V (uvRow (8*(b:ℤ)) 1 (8*(b:ℤ))) (by simp [skewTriangle])
  unfold Holds at L M R
  rw [uvRow_eval] at L M R
  norm_num [uvRow] at L M R
  have LL : -(16*x)*u+v 1≤ -(4*x) := by dsimp [x,u]; nlinarith only [L]
  have MM : 4*x*u-v 1≤x := by dsimp [x,u]; nlinarith only [M]
  have RR : 8*x*u+v 1≤8*x := by dsimp [x,u]; nlinarith only [R]
  have A : (1:ℚ)/4≤u := by
    by_contra! H
    have Q := mul_lt_mul_of_pos_left H pos
    nlinarith only [LL,MM,Q]
  have D : u≤(3:ℚ)/4 := by
    by_contra! H
    have Q := mul_lt_mul_of_pos_left H pos
    nlinarith only [MM,RR,Q]
  have E := mul_le_mul_of_nonneg_left A pos.le
  exact ⟨A,D,by nlinarith only [MM,E],by nlinarith only [RR,E]⟩

theorem skew_bounded (b : ℕ) (B : 1≤b) : BoundedRelaxation (skewTriangle b) := by
  refine ⟨6*(b:ℚ)+1,by positivity,?_⟩
  intro v V i I
  change i<2 at I
  obtain ⟨L,U,P,Q⟩ := skew_ranges b B v V
  have E : i=0 ∨ i=1 := by omega
  apply abs_le.mpr
  rcases E with rfl|rfl <;> constructor <;> linarith [show (0:ℚ)≤b by positivity]

def pointUV (u v : ℚ) (j : ℕ) : ℚ := if j=0 then u+v else v

theorem pointUV_eval (c d e : ℤ) (u v : ℚ) :
    lin (pointUV u v) (uvRow c d e).terms=(c:ℚ)*u+(d:ℚ)*v := by
  rw [uvRow_eval]
  simp [pointUV]

def point1 : ℕ→ℚ := pointUV (1/4) 0
def point2 (b : ℕ) : ℕ→ℚ := pointUV (1/2) (4*(b:ℚ))
def point3 (b : ℕ) : ℕ→ℚ := pointUV (3/4) (2*(b:ℚ))

theorem skew_vertices (b : ℕ) :
    System point1 (skewTriangle b).rows ∧ System (point2 b) (skewTriangle b).rows ∧
    System (point3 b) (skewTriangle b).rows := by
  have N : (0:ℚ)≤b := by positivity
  refine ⟨?_,?_,?_⟩ <;> intro r R <;>
    simp only [skewTriangle,List.mem_cons,List.not_mem_nil,or_false] at R <;>
    rcases R with rfl|rfl|rfl <;> simp only [Holds,point1,point2,point3] <;>
    rw [pointUV_eval] <;> norm_num [uvRow] <;> linarith

theorem uv_primitive (c d e : ℤ) (D : d=1 ∨ d= -1) :
    divisor (coeffOf 2 (uvRow c d e).terms)=1 := by
  let a := coeffOf 2 (uvRow c d e).terms
  have L : (divisor a:ℤ)∣c := by
    simpa [a,coeffOf,coeff,uvRow] using divisor_dvd_coeff a (0:Fin 2)
  have R : (divisor a:ℤ)∣d-c := by
    simpa [a,coeffOf,coeff,uvRow] using divisor_dvd_coeff a (1:Fin 2)
  have T : (divisor a:ℤ)∣d := by simpa using (dvd_add R L)
  have J : (divisor a:ℤ)∣(1:ℤ) := by
    rcases D with rfl|rfl
    · exact T
    · simpa using dvd_neg.mpr T
  exact Nat.dvd_one.mp (by exact_mod_cast J)

theorem uv_normal_eval (c d e : ℤ) (D : d=1 ∨ d= -1) (v : ℕ→ℚ) :
    lin v (denseTerms (primitiveNormal (coeffOf 2 (uvRow c d e).terms)))=
      lin v (uvRow c d e).terms := by
  have S : ∀ t∈(uvRow c d e).terms,t.1<2 := by
    intro t T
    simp only [uvRow,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl <;> norm_num [skewTriangle]
  simpa [uv_primitive c d e D] using (normalized_row (n:=1) (uvRow c d e) v S).symm

theorem uv_candidate_eval (c d e : ℤ) (D : d=1 ∨ d= -1) (a : Fin 2→ℤ)
    (H : rowCandidate 1 (uvRow c d e)=some a) (v : ℕ→ℚ) :
    lin v (denseTerms a)=lin v (uvRow c d e).terms := by
  unfold rowCandidate at H
  dsimp only at H
  split at H
  · cases H
    exact uv_normal_eval c d e D v
  · contradiction

theorem axis_eval {n : ℕ} (i : Fin (n+1)) (v : ℕ→ℚ) :
    lin v (denseTerms (axisAt i))=v i.val := by
  rw [lin_dense]
  unfold qform
  classical
  rw [Finset.sum_eq_single i]
  · simp [axisAt]
  · intro j _ N
    simp [axisAt,N]
  · simp

theorem skew_candidate_width (b : ℕ) (B : 1≤b) (a : Fin 2→ℤ)
    (A : a∈firstAxis 1 (skewTriangle b).rows::candidates 1 (skewTriangle b).rows) :
    ∃ v w,System v (skewTriangle b).rows ∧ System w (skewTriangle b).rows ∧
      ((3*b:ℕ):ℚ)≤lin w (denseTerms a)-lin v (denseTerms a) := by
  obtain ⟨VA,VB,VC⟩ := skew_vertices b
  have N : (1:ℚ)≤b := by exact_mod_cast B
  rcases List.mem_cons.mp A with E|E
  · subst a
    refine ⟨point1,point2 b,VA,VB,?_⟩
    have H : firstAxis 1 (skewTriangle b).rows = axisAt (0 : Fin 2) := by
      funext i
      by_cases D : i=(0:Fin 2)
      · subst i; rfl
      · have K : i.val≠0 := fun e=>D (Fin.ext e)
        simp only [firstAxis,axisAt,if_neg K,if_neg D]
    rw [H,axis_eval,axis_eval]
    norm_num [point1,point2,pointUV]; try linarith
  · rcases List.mem_append.mp E with E|E
    · obtain ⟨r,R,H⟩ := List.mem_filterMap.mp E
      simp only [skewTriangle,List.mem_cons,List.not_mem_nil,or_false] at R
      rcases R with rfl|rfl|rfl
      · refine ⟨point3 b,point1,VC,VA,?_⟩
        rw [uv_candidate_eval _ _ _ (Or.inl rfl) a H,uv_candidate_eval _ _ _ (Or.inl rfl) a H]
        unfold point1 point3
        rw [pointUV_eval,pointUV_eval]
        norm_num; try linarith
      · refine ⟨point2 b,point1,VB,VA,?_⟩
        rw [uv_candidate_eval _ _ _ (Or.inr rfl) a H,uv_candidate_eval _ _ _ (Or.inr rfl) a H]
        unfold point1 point2
        rw [pointUV_eval,pointUV_eval]
        norm_num; try linarith
      · refine ⟨point1,point2 b,VA,VB,?_⟩
        rw [uv_candidate_eval _ _ _ (Or.inl rfl) a H,uv_candidate_eval _ _ _ (Or.inl rfl) a H]
        unfold point1 point2
        rw [pointUV_eval,pointUV_eval]
        norm_num; try linarith
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp E
      refine ⟨point1,point2 b,VA,VB,?_⟩
      rw [axis_eval,axis_eval]
      fin_cases j <;> (norm_num [point1,point2,pointUV]; try linarith only [N])

theorem skew_oblique (b : ℕ) (B : 1≤b) :
    ∃ p,proposeSplit (skewTriangle b) [(0,1),(1,-1)] 0=some p := by
  apply (proposeSplit_exact (skewTriangle b) _ 0 (skew_scope b) ?_).mpr
  · intro v V
    obtain ⟨L,U,_,_⟩ := skew_ranges b B v V
    norm_num [lin]
    constructor <;> linarith
  · intro t T
    simp only [List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl <;> norm_num [skewTriangle]

theorem skew_integer_free (b : ℕ) (B : 1≤b) :
    ¬∃ xs,check (skewTriangle b) xs=true := by
  obtain ⟨p,P⟩ := skew_oblique b B
  exact checkNumbered_sound _ p (proposeSplit_sound _ _ _ _ P)

theorem skew_adaptive_exponential (b : ℕ) (B : 1≤b) :
    ∃ p,adaptiveProof (skewTriangle b)=some p ∧ checkNumbered (skewTriangle b) p=true ∧
      3*b+2≤(proofShape p).leaves := by
  obtain ⟨p,P⟩ := (adaptiveProof_exact _ (skew_scope b) (skew_bounded b B)).mpr (skew_integer_free b B)
  exact ⟨p,P,adaptiveProof_sound _ _ P,adaptive_wide_proof (skewTriangle b).rows
    (skew_scoped b) ⟨point1,(skew_vertices b).1⟩ (skew_bounded b B)
    (3*b) (skew_candidate_width b B) p P⟩

/-- The wide-candidate obstruction is outside the affine-hull-free class:
    its rationally feasible set has no globally tight input inequality. -/
theorem skew_no_tight (b : ℕ) (B : 1≤b) (r : Row) (R : r∈(skewTriangle b).rows) :
    ¬Tight (skewTriangle b).rows r := by
  intro T
  obtain ⟨A,C,D⟩ := skew_vertices b
  have Z : (1:ℚ)≤b := by exact_mod_cast B
  simp only [skewTriangle,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl
  · specialize T (point3 b) D
    simp only [point3,pointUV_eval] at T
    norm_num [uvRow] at T
    linarith
  · specialize T (point2 b) C
    simp only [point2,pointUV_eval] at T
    norm_num [uvRow] at T
    linarith
  · specialize T point1 A
    simp only [point1,pointUV_eval] at T
    norm_num [uvRow] at T
    linarith

theorem skew_hull_has_integer (b : ℕ) (B : 1≤b) :
    ¬HullIntegerFree (skewTriangle b).rows := by
  intro H
  exact H ⟨fun _=>0, fun r R T=>(skew_no_tight b B r R T).elim⟩

#print axioms skew_oblique
#print axioms skew_hull_has_integer
#print axioms skew_adaptive_exponential
end BurningVerified.Symbolic.Refute.Transport
