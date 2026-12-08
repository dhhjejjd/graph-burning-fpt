import AxisBounds
set_option maxHeartbeats 2000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

/-- A detected orthogonal complement provides width zero, without a
    flatness premise or search in the enclosing box. -/
theorem found_affine_normal (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base)
    (q : Q3) (J : findFrame (spatialDirs base)=.inl q) :
    ∃ a u, findSpatial base 1=some a ∧ Lattice.divisor a=1 ∧
      (normalBand base a).lower=some u ∧ (normalBand base a).upper=some u ∧
      ∃ lo hi,(normalBand base a).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤1 := by
  let a := Lattice.primitiveNormal (clear q)
  have N : findSpatial base 1=some a := by simp [findSpatial,findNarrow,J,a]
  have Z := findFrame_exact (spatialDirs base)
  simp only [J] at Z
  have P := Lattice.primitiveNormal_primitive _ (clear_nz q Z.1)
  have Zero (d : Q3) (D : d∈spatialDirs base) : dotQ d (castQ a)=0 := by
    have G : (Lattice.divisor (clear q):ℚ)≠0 := by
      exact_mod_cast (Lattice.divisor_pos_of_nonzero _ (clear_nz q Z.1)).ne'
    have E : dotQ d (castQ (clear q))=0 := by
      rw [dot_comm d,clear_dot,dot_comm q,Z.2 _ D,mul_zero]
    rw [divide_dot] at E
    exact (mul_eq_zero.mp E).resolve_left G
  obtain ⟨v,V⟩ := F
  let b := lin v (denseTerms a)
  have H (w : ℕ→ℚ) (Y : System w base) : lin w (denseTerms a)=b := by
    have G₁ := bounded_points base W B
    have PV := (pack_exact base W v).mpr V
    have PW := (pack_exact base W w).mpr Y
    obtain ⟨p,Pp,A⟩ := vertex_dominates _ G₁ (pack v) (castQ a) PV
    obtain ⟨q,Qq,C⟩ := vertex_dominates _ G₁ (pack w) (castQ a) PW
    obtain ⟨r,Rr,D⟩ := vertex_dominates _ G₁ (pack v) (negateQ (castQ a)) PV
    obtain ⟨s,Ss,E⟩ := vertex_dominates _ G₁ (pack w) (negateQ (castQ a)) PW
    have negL (x : Q3) : dotQ (negateQ (castQ a)) x = -dotQ (castQ a) x := by
      rw [dot_comm,dot_negate,dot_comm x]
    rw [negL,negL] at D E
    have eqAt (m n : Q3) (M : m∈vertices (base.map rowData)) (N : n∈vertices (base.map rowData)) :
        dotQ (castQ a) m=dotQ (castQ a) n := by
      have Q : subQ m n∈spatialDirs base := List.mem_flatMap.mpr ⟨m,M,List.mem_map.mpr ⟨n,N,rfl⟩⟩
      have G := Zero _ Q
      rw [dot_comm (subQ m n),dot_sub] at G
      exact sub_eq_zero.mp G
    have G := eqAt p s Pp Ss
    have K := eqAt q r Qq Rr
    unfold b
    rw [lin_castQ,lin_castQ]
    linarith only [A,C,D,E,G,K]
  obtain ⟨C,D⟩ := (normalBand_constant_iff a base W (show RationalFeasible base from ⟨v,V⟩) B b).mpr H
  exact ⟨a,b,N,P,C,D,ceilR b,b.floor,
    ((normalBand base a).finiteLevels_spec _ _).mpr ⟨b,b,C,D,rfl,rfl⟩,constant_window_le_one b⟩

#print axioms found_affine_normal
end BurningVerified.Symbolic.Refute.Spatial
