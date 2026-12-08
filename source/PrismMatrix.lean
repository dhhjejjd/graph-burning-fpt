import WidthAdversary
set_option maxHeartbeats 2400000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def prismRows (b : ℕ) : List Row :=
  let B : ℤ := b
  [denseRow ![-1,-1,0] 0,
   denseRow ![1-8*B,1-12*B,-20*B] (-B),
   denseRow ![1+8*B,1+12*B,20*B] (3*B),
   denseRow ![0,0,1] B,
   denseRow ![0,0,-1] 0]

theorem prism_scope (b : ℕ) : wellScoped 3 (prismRows b) := by
  intro r R t T
  simp only [prismRows,List.mem_cons,List.not_mem_nil,or_false] at R
  rcases R with rfl|rfl|rfl|rfl|rfl <;> exact dense_scope _ t T

theorem prism_rows_exact (b : ℕ) (v : ℕ→ℚ) :
    System v (prismRows b) ↔ Prism (b:ℚ) (pack v) := by
  simp [System,Holds,prismRows,denseRow,lin_castQ,castQ,dotQ,Prism,narrowForm,longForm,pack]
  constructor
  · rintro ⟨A,B,C,D,E⟩
    exact ⟨by linarith only [A],by linarith only [B],by linarith only [C],by linarith only [E],by linarith only [D]⟩
  · rintro ⟨A,B,C,D,E⟩
    exact ⟨by linarith only [A],by linarith only [B],by linarith only [C],by linarith only [E],by linarith only [D]⟩

theorem prism_bounded (b : ℕ) (K : 4≤b) :
    BoundedRelaxation ⟨3,prismRows b⟩ := by
  have BK : (4:ℚ)≤b := by exact_mod_cast K
  refine ⟨8*(b:ℚ)+1,by linarith only [BK],?_⟩
  intro v V i I
  have X := (prism_rows_exact b v).mp V
  obtain ⟨S,T,U⟩ := prism_bounds (b:ℚ) (by linarith only [BK]) _ X
  obtain ⟨T0,_,_,Z0,Z1⟩ := X
  let p := pack v
  have x : p.1=3*longForm p-narrowForm p+5*p.2.2 := by unfold longForm narrowForm; ring
  have y : p.2.1=narrowForm p-2*longForm p-5*p.2.2 := by unfold longForm narrowForm; ring
  change 1/4≤narrowForm p at S
  change narrowForm p≤3/4 at T
  change longForm p≤b at U
  change 0≤longForm p at T0
  change 0≤p.2.2 at Z0
  change p.2.2≤b at Z1
  have In : i=0 ∨ i=1 ∨ i=2 := by change i<3 at I; omega
  rcases In with rfl|rfl|rfl
  · change |p.1|≤_
    exact abs_le.mpr ⟨by linarith only [x,S,T,U,T0,Z0,Z1],by linarith only [x,S,T,U,T0,Z0,Z1]⟩
  · change |p.2.1|≤_
    exact abs_le.mpr ⟨by linarith only [y,S,T,U,T0,Z0,Z1],by linarith only [y,S,T,U,T0,Z0,Z1]⟩
  · change |p.2.2|≤_
    exact abs_le.mpr ⟨by linarith only [Z0,BK],by linarith only [Z1,BK]⟩

theorem prism_rational_feasible (b : ℕ) (K : 4≤b) :
    RationalFeasible (prismRows b) := by
  have BK : (4:ℚ)≤b := by exact_mod_cast K
  let p := prismPoint (1/2) 0 0
  refine ⟨pointVal p,(prism_rows_exact b _).mpr ?_⟩
  rw [pack_pointVal]
  exact prismPoint_intro _ _ _ _ (by norm_num) (by linarith only [BK]) (by linarith only [BK])
    (by norm_num) (by linarith only [BK])

theorem prism_checked_no_model (b : ℕ) (K : 4≤b) :
    ¬∃ xs, Symbolic.check ⟨3,prismRows b⟩ xs=true := by
  rintro ⟨xs,G⟩
  have V : System (fun i=>(modelVal xs i:ℚ)) (prismRows b) := by
    intro r R
    have E := ((Symbolic.check_iff ⟨3,prismRows b⟩ xs).mp G).2 r R
    unfold Holds
    change dot (modelVal xs) r.terms≤r.rhs at E
    rw [Transport.lin_int]
    exact_mod_cast E
  have P := (prism_rows_exact b _).mp V
  have BK : (4:ℚ)≤b := by exact_mod_cast K
  exact prism_no_int b (by linarith only [BK]) (tuple xs) P

theorem prism_width_equiv (b : ℕ) (K : 4≤b) (a : Fin 3→ℤ) :
    HasShort (prismRows b) a 4 ↔ PrismNarrow (b:ℚ) a := by
  let base := prismRows b
  have W : wellScoped 3 base := prism_scope b
  have B : BoundedRelaxation ⟨3,base⟩ := prism_bounded b K
  have F : RationalFeasible base := prism_rational_feasible b K
  have V (p : Q3) : Feas (base.map rowData) p ↔ Prism (b:ℚ) p := by
    rw [← pack_pointVal p]
    rw [pack_exact base W]
    exact prism_rows_exact b _
  constructor
  · rintro ⟨l,u,L,U,H,Width⟩ p q P Q
    norm_num at Width
    have M (t : Q3) (T : Prism (b:ℚ) t) : (normalBand base a).Contains (dotQ (castQ a) t) := by
      apply (directionBand_exact ⟨3,base⟩ _ W (dense_scope a) _).mpr
      refine ⟨pointVal t, (pack_exact base W _).mp ?_,?_⟩
      · rw [pack_pointVal]
        exact (V t).mpr T
      · rw [lin_castQ,pack_pointVal]
    have A := M p P
    have C := M q Q
    rw [abs_lt]
    exact ⟨by linarith only [A.2.1 l L,C.2.2 u U,Width],
      by linarith only [A.2.2 u U,C.2.1 l L,Width]⟩
  · intro H
    apply (vertices_exact_width base W B F a _).mp
    intro d D
    obtain ⟨p,P,Q'⟩ := List.mem_flatMap.mp D
    obtain ⟨q,Q,rfl⟩ := List.mem_map.mp Q'
    rw [dot_comm (subQ p q),dot_sub]
    exact H p q ((V p).mp (vertex_admissible _ _ P))
      ((V q).mp (vertex_admissible _ _ Q))

theorem prism_find_works (b : ℕ) (K : 4≤b) :
    ∃ a, findSpatial (prismRows b) 4=some a ∧
      a 0=2*(a 1-a 0) ∧ a 1=3*(a 1-a 0) ∧ a 2=5*(a 1-a 0) := by
  have BK : (4:ℚ)≤b := by exact_mod_cast K
  have W := prism_scope b
  have B := prism_bounded b K
  have F := prism_rational_feasible b K
  let a : Fin 3→ℤ := ![2,3,5]
  obtain ⟨c,C⟩ := findSpatial_complete _ W B F 4 (by decide)
    a ⟨0,by decide⟩ ((prism_width_equiv b K a).mpr (prism_short_exists _ BK))
  have Q := (findSpatial_sound _ W B F 4 c C).2
  exact ⟨c,C,prism_short_only _ BK c ((prism_width_equiv b K c).mp Q)⟩

theorem prism_auto_refutes (b : ℕ) (K : 4≤b) :
    ∃ p,solveByWidth 4 (prismRows b)=some (.inr p) ∧ checkNumbered ⟨3,prismRows b⟩ p=true ∧
      Planar.purePlanarTree p=true ∧ (proofShape p).nodes≤243 := by
  have W := prism_scope b
  have B := prism_bounded b K
  have F := prism_rational_feasible b K
  obtain ⟨c,C,_⟩ := prism_find_works b K
  obtain ⟨p,R,S,P,_,T⟩ := solveByWidth_refutation _ W B (prism_checked_no_model b K)
    (.inr ⟨c,findSpatial_sound _ W B F 4 c C⟩)
  exact ⟨p,R,S,P,T⟩

#print axioms prism_find_works
#print axioms prism_auto_refutes
#print axioms prism_rows_exact
#print axioms prism_checked_no_model
end BurningVerified.Symbolic.Refute.Spatial
