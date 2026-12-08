import PlanarFull
import UnboundedHull
import FastMatrixBox
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem vectorAt_primitivePair (u : Z2) :
    vectorAt (primitivePair u)=primitiveNormal (vectorAt u) := by
  funext i
  fin_cases i <;> rfl

theorem vectorAt_nz (u : Z2) (U : u≠(0,0)) :
    ∃ i,vectorAt u i≠0 := by
  by_cases H : u.1=0
  · exact ⟨1,fun J=>U (Prod.ext H J)⟩
  · exact ⟨0,H⟩

theorem normalized_linZQ (u : Z2) (z : Q2) :
    linZQ u z=(divisor (vectorAt u):ℚ)*linZQ (primitivePair u) z := by
  have H (i : Fin 2) := by
    simpa only [form_basis] using divide_form (vectorAt u) (Pi.single i 1)
  have C : (u.1:ℚ)=(divisor (vectorAt u):ℚ)*((primitivePair u).1:ℚ) := by
    exact_mod_cast (H 0)
  have D : (u.2:ℚ)=(divisor (vectorAt u):ℚ)*((primitivePair u).2:ℚ) := by
    exact_mod_cast (H 1)
  unfold linZQ
  rw [C,D]
  ring

def orthogonalQ (p q : Q2) : Q2 :=
  (- (subQ q p).2,(subQ q p).1)

def rawLine (p q : Q2) : Z2 :=
  let d := orthogonalQ p q
  toZ (d.1.den*d.2.den) d

theorem raw_line_spec (p q z : Q2) :
    linZQ (rawLine p q) z-linZQ (rawLine p q) p=
      (((orthogonalQ p q).1.den*(orthogonalQ p q).2.den:ℕ):ℚ)*detQ (subQ q p) (subQ z p) := by
  let v := orthogonalQ p q
  let d := v.1.den*v.2.den
  have A : ((rawLine p q).1:ℚ)=(d:ℚ)*v.1 := scaleQ_exact d v.1 (Nat.dvd_mul_right _ _)
  have B : ((rawLine p q).2:ℚ)=(d:ℚ)*v.2 := scaleQ_exact d v.2 (Nat.dvd_mul_left _ _)
  unfold linZQ
  rw [A,B]
  change _=(d:ℚ)*detQ (subQ q p) (subQ z p)
  unfold v orthogonalQ subQ detQ
  ring

theorem raw_line_nonzero (p q : Q2) (D : p≠q) : rawLine p q≠(0,0) := by
  let v := orthogonalQ p q
  let d := v.1.den*v.2.den
  have A : ((rawLine p q).1:ℚ)=(d:ℚ)*v.1 := scaleQ_exact d v.1 (Nat.dvd_mul_right _ _)
  have B : ((rawLine p q).2:ℚ)=(d:ℚ)*v.2 := scaleQ_exact d v.2 (Nat.dvd_mul_left _ _)
  have P : 0<(d:ℚ) := by exact_mod_cast Nat.mul_pos v.1.den_pos v.2.den_pos
  intro H
  rw [H] at A B
  simp only [Int.cast_zero] at A B
  have X := (mul_eq_zero.mp A.symm).resolve_left P.ne'
  have Y := (mul_eq_zero.mp B.symm).resolve_left P.ne'
  apply D
  change -(q.2-p.2)=0 at X
  change q.1-p.1=0 at Y
  exact Prod.ext (by linarith) (by linarith)

theorem finite_from_constant (base : List Row) (W : wellScoped 2 base)
    (F : RationalFeasible base) (c : Z2) (q : ℚ)
    (C : ∀ v,System v base → lin v (denseTerms (vectorAt c))=q) :
    ∃ lo hi,(normalBand base (vectorAt c)).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14 := by
  obtain ⟨L,U⟩ := projected_constant_endpoints (vectorAt c) base W F q C
  exact ⟨ceilR q,q.floor,((normalBand base (vectorAt c)).finiteLevels_spec _ _).mpr
    ⟨q,q,L,U,rfl,rfl⟩,(constant_window_le_one q).trans (by decide)⟩

theorem finite_point_first_axis (base : List Row) (W : wellScoped 2 base)
    (F : RationalFeasible base) (B : BoundedRelaxation ⟨2,base⟩)
    (p : Q2) (P : vertices (base.map rowData)=[p]) :
    ∃ lo hi,(normalBand base (vectorAt (1,0))).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14 := by
  apply finite_from_constant base W F (1,0) p.1
  intro v V
  have G := bounded_points base W B
  have X := fea_val base v W V
  obtain ⟨y,Y,A⟩ := vertex_dominates (base.map rowData) G (v 0,v 1) (1,0) X
  obtain ⟨z,Z,D⟩ := vertex_dominates (base.map rowData) G (v 0,v 1) (-(1:ℚ),0) X
  simp [P] at Y Z
  subst y z
  norm_num [dotQ] at A D
  rw [lin_vectorAt]
  simp only [linZQ,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero]
  linarith only [A,D]

theorem finite_collinear (base : List Row) (W : wellScoped 2 base)
    (F : RationalFeasible base) (B : BoundedRelaxation ⟨2,base⟩)
    (p q : Q2) (P : p∈vertices (base.map rowData)) (Q : q∈vertices (base.map rowData))
    (D : p≠q) (H : ¬0<(maxTriangle (vertices (base.map rowData))).resolving) :
    divisor (vectorAt (lineNormal p q))=1 ∧
      ∃ lo hi,(normalBand base (vectorAt (lineNormal p q))).finiteLevels=some (lo,hi) ∧ windowCount lo hi≤14 := by
  let a := rawLine p q
  let c := lineNormal p q
  have E : c=primitivePair a := rfl
  have NZ := vectorAt_nz a (raw_line_nonzero p q D)
  have PP : divisor (vectorAt c)=1 := by
    rw [E,vectorAt_primitivePair]
    exact primitiveNormal_primitive _ NZ
  have Pos : (0:ℚ)<divisor (vectorAt a) := by exact_mod_cast divisor_pos_of_nonzero _ NZ
  have T (z : Q2) (Z : Feas (base.map rowData) z) :
      detQ (subQ q p) (subQ z p)=0 := by
    let v := orthogonalQ p q
    have V (w : Q2) : dotQ v (subQ w p)=detQ (subQ q p) (subQ w p) := by
      unfold v orthogonalQ dotQ detQ; ring
    have J (w : Q2) (K : w∈vertices (base.map rowData)) : |dotQ v (subQ w p)|≤0 := by
      rw [V]
      exact (maxTriangle_bounds _ p q w P Q K).trans (le_of_not_gt H)
    have M := shifted_objective_bound (base.map rowData) (bounded_points base W B) p v z Z 0 J
    rw [V,abs_le] at M
    linarith only [M.1,M.2]
  refine ⟨PP,finite_from_constant base W F c (linZQ c p) ?_⟩
  intro v V
  rw [lin_vectorAt]
  have J := raw_line_spec p q (v 0,v 1)
  rw [T _ (fea_val base v W V),mul_zero] at J
  rw [normalized_linZQ a (v 0,v 1),normalized_linZQ a p,← E,← mul_sub] at J
  exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left Pos.ne')

/-- Native two-column solver covers every bounded rational feasible set,
    including degenerate dimensions; no external direction oracle. -/
theorem solve_planar_total (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) :
    ∃ r,solvePlanar ⟨2,base⟩=some r := by
  by_cases F : RationalFeasible base
  · let ps := vertices (base.map rowData)
    by_cases H : 0<(maxTriangle ps).resolving
    · exact solve_planar_full_dimension base W F B H
    · cases V : ps with
      | nil =>
        obtain ⟨v,V'⟩ := F
        obtain ⟨q,Q,_⟩ := vertex_dominates (base.map rowData) (bounded_points base W B)
          (v 0,v 1) (0,0) (fea_val base v W V')
        change q∈ps at Q
        simp [V] at Q
      | cons p tail =>
        cases tail with
        | nil =>
          have C : chooseFromPolygon ps=some (pointProposal p) := by rw [V]; rfl
          have D := finite_point_first_axis base W F B p V
          have I : vectorAt (1,0)=axisAt (0:Fin 2) := by funext i; fin_cases i <;> rfl
          exact solve_planar_of_choice base W F B (1,0) _ C
            (.inr ⟨I ▸ axisAt_primitive (0:Fin 2),D⟩)
        | cons q rs =>
          have D : p≠q := by
            have N : ps.Nodup := Symbolic.FastMatrix.dedup_nodup _
            rw [V] at N
            exact fun J=>(List.nodup_cons.mp N).1 (List.mem_cons.mpr (Or.inl J))
          have P : p∈ps := by simp [V]
          have Q : q∈ps := by simp [V]
          have C : chooseFromPolygon ps=some (lineNormal p q,none) := by
            rw [V] at H ⊢
            simp [chooseFromPolygon,H]
          exact solve_planar_of_choice base W F B (lineNormal p q) none C
            (.inr (finite_collinear base W F B p q P Q D H))
  · exact root_empty_total base W F

#print axioms solve_planar_total
end BurningVerified.Symbolic.Refute.Planar
