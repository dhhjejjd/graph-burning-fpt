import PlanarReduced
set_option maxHeartbeats 2600000

namespace BurningVerified.Symbolic.Refute.Planar

abbrev Z2 := ℤ×ℤ

def dotZ (p q : Z2) : ℤ := p.1*q.1+p.2*q.2
def sqZ (p : Z2) : ℤ := dotZ p p
def detZ (p q : Z2) : ℤ := p.1*q.2-p.2*q.1
def sh (k : ℤ) (p q : Z2) : Z2 := (q.1-k*p.1,q.2-k*p.2)
def zcomb (a b t : Z2) : Z2 := (a.1*t.1+b.1*t.2,a.2*t.1+b.2*t.2)

theorem sqZ_nonneg (p : Z2) : 0≤sqZ p := by
  unfold sqZ dotZ
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem sqZ_pos (p : Z2) (H : p≠(0,0)) : 0<sqZ p := by
  rcases p with ⟨x,y⟩
  have N : x≠0 ∨ y≠0 := by
    by_cases X : x=0
    · right
      intro Y
      exact H (by simp [X,Y])
    · exact Or.inl X
  unfold sqZ dotZ
  rcases N with X|Y
  · have P : 0<x*x := mul_self_pos.mpr X
    exact add_pos_of_pos_of_nonneg P (mul_self_nonneg y)
  · have Q : 0<y*y := mul_self_pos.mpr Y
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg x) Q

/-- Euclidean division gives nearest integer, with ties rounded up. -/
def nearest (a d : ℤ) : ℤ := (2*a+d)/(2*d)

theorem nearest_error (a d : ℤ) (D : 0<d) :
    -d≤2*(a-nearest a d*d) ∧ 2*(a-nearest a d*d)<d := by
  let x := 2*a+d
  have P : 0<2*d := by omega
  have S := Int.emod_nonneg x P.ne'
  have U := Int.emod_lt_of_pos x P
  have V := Int.emod_add_mul_ediv x (2*d)
  change x%(2*d)+(2*d)*nearest a d=x at V
  have H : (2*d)*nearest a d=2*(nearest a d*d) := by ring
  rw [H] at V
  dsimp [x] at S U V
  omega

theorem dot_shear (k : ℤ) (p q : Z2) :
    dotZ p (sh k p q)=dotZ p q-k*sqZ p := by
  simp only [sqZ,dotZ,sh]
  ring
theorem sq_shear (k : ℤ) (p q : Z2) :
    sqZ (sh k p q)=sqZ q-2*k*dotZ p q+k^2*sqZ p := by
  simp only [sqZ,dotZ,sh]
  ring
theorem shear_det (k : ℤ) (p q : Z2) : detZ p (sh k p q)=detZ p q := by
  unfold detZ sh; ring
theorem swap_det (p q : Z2) : detZ q p= -(detZ p q) := by
  unfold detZ; ring
theorem shear_comb (a b p q : Z2) (k : ℤ) :
    zcomb a b (sh k p q)=sh k (zcomb a b p) (zcomb a b q) := by
  apply Prod.ext <;> (simp only [zcomb,sh]; ring)
theorem det_comb (a b p q : Z2) :
    detZ (zcomb a b p) (zcomb a b q)=detZ a b*detZ p q := by
  unfold detZ zcomb; ring

structure Frame where
  p : Z2
  q : Z2
  u : Z2
  v : Z2
  deriving Repr, DecidableEq

def Frame.initial (p q : Z2) : Frame := ⟨p,q,(1,0),(0,1)⟩

def Frame.Valid (s : Frame) (a b : Z2) : Prop :=
  s.p=zcomb a b s.u ∧ s.q=zcomb a b s.v ∧ |detZ s.u s.v|=1

theorem initial_valid (a b : Z2) : (Frame.initial a b).Valid a b := by
  simp [Frame.Valid,Frame.initial,zcomb,detZ]

def Frame.shear (s : Frame) : Frame :=
  let k := nearest (dotZ s.p s.q) (sqZ s.p)
  ⟨s.p,sh k s.p s.q,s.u,sh k s.u s.v⟩

def Frame.swap (s : Frame) : Frame := ⟨s.q,s.p,s.v,s.u⟩

theorem shear_valid (a b : Z2) (s : Frame) (V : s.Valid a b) : s.shear.Valid a b := by
  obtain ⟨P,Q,D⟩ := V
  unfold Frame.shear Frame.Valid
  dsimp only
  refine ⟨P,?_,?_⟩
  · rw [shear_comb]
    simp only [P.symm,Q.symm]
  · rwa [shear_det]

theorem swap_valid (a b : Z2) (s : Frame) (V : s.Valid a b) : s.swap.Valid a b := by
  obtain ⟨P,Q,D⟩ := V
  refine ⟨Q,P,?_⟩
  change |detZ s.v s.u|=1
  rwa [swap_det,abs_neg]

theorem valid_det_ne (a b : Z2) (s : Frame) (V : s.Valid a b) (H : detZ a b≠0) :
    detZ s.p s.q≠0 := by
  obtain ⟨P,Q,D⟩ := V
  rw [P,Q,det_comb]
  refine mul_ne_zero H ?_
  intro E
  simp [E] at D

theorem valid_p_pos (a b : Z2) (s : Frame) (V : s.Valid a b) (H : detZ a b≠0) :
    0<sqZ s.p := by
  apply sqZ_pos
  intro E
  have N := valid_det_ne a b s V H
  simp [E,detZ] at N

def gauss (s : Frame) : Frame :=
  let r := s.shear
  if _h : sqZ r.q<sqZ s.p then gauss r.swap else r
termination_by (sqZ s.p).toNat
decreasing_by
  change (sqZ r.q).toNat < (sqZ s.p).toNat
  have E := sqZ_nonneg r.q
  omega

def Frame.Reduced (s : Frame) : Prop :=
  0<sqZ s.p ∧ sqZ s.p≤sqZ s.q ∧ |2*dotZ s.p s.q|≤sqZ s.p

theorem gauss_correct (a b : Z2) (H : detZ a b≠0) (s : Frame) (V : s.Valid a b) :
    (gauss s).Valid a b ∧ (gauss s).Reduced := by
  have main (k : ℕ) : ∀ s : Frame, (sqZ s.p).toNat=k→s.Valid a b→
      (gauss s).Valid a b ∧ (gauss s).Reduced := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s K V
      have P := valid_p_pos a b s V H
      rw [gauss]
      split
      · rename_i E
        have T : (sqZ s.shear.swap.p).toNat<k := by
          change (sqZ s.shear.q).toNat<k
          have F := sqZ_nonneg s.shear.q
          omega
        exact ih _ T _ rfl (swap_valid a b _ (shear_valid a b s V))
      · rename_i E
        refine ⟨shear_valid a b s V, P, le_of_not_gt E,?_⟩
        change |2*dotZ s.p (sh (nearest (dotZ s.p s.q) (sqZ s.p)) s.p s.q)|≤sqZ s.p
        rw [dot_shear,abs_le]
        obtain ⟨L,U⟩ := nearest_error (dotZ s.p s.q) (sqZ s.p) P
        exact ⟨L,U.le⟩
  exact main _ s rfl V

theorem gauss_reduced (a b : Z2) (H : detZ a b≠0) :
    (gauss (Frame.initial a b)).Valid a b ∧ (gauss (Frame.initial a b)).Reduced :=
  gauss_correct a b H _ (initial_valid a b)

theorem reduced_frame_shortest (s : Frame) (R : s.Reduced) (m n : ℤ) (H : m≠0 ∨ n≠0) :
    sqZ s.p≤sqZ (zcomb s.p s.q (m,n)) := by
  have T : sqZ (zcomb s.p s.q (m,n))=
      sqZ s.p*m^2+2*dotZ s.p s.q*m*n+sqZ s.q*n^2 := by
    unfold sqZ dotZ zcomb
    ring
  rw [T]
  exact_mod_cast (reduced_shortest (sqZ s.p:ℚ) (dotZ s.p s.q:ℚ) (sqZ s.q:ℚ)
    (by exact_mod_cast R.1) (by exact_mod_cast R.2.1)
    (by exact_mod_cast R.2.2) m n H)

theorem reduced_near_swap_terminal (p q : Z2) (P : sqZ q<sqZ p) (A : sqZ p≤2*sqZ q)
    (C : |2*dotZ p q|≤sqZ p) :
    sqZ q≤sqZ (sh (nearest (dotZ q p) (sqZ q)) q p) := by
  let k := nearest (dotZ q p) (sqZ q)
  have S : 0<sqZ q := by omega
  have E : dotZ q p=dotZ p q := by unfold dotZ; ring
  obtain ⟨L,U⟩ := nearest_error (dotZ q p) (sqZ q) S
  obtain ⟨C1,C2⟩ := abs_le.mp C
  have CL : -2*sqZ q≤2*dotZ q p := by rw [E]; omega
  have CU : 2*dotZ q p≤2*sqZ q := by rw [E]; omega
  have L' : -(sqZ q)≤2*(dotZ q p-k*sqZ q) := L
  have U' : 2*(dotZ q p-k*sqZ q)<sqZ q := U
  have KL : -1≤k := by
    by_contra! J
    have K := mul_le_mul_of_nonneg_right (show k≤ -2 by omega) S.le
    nlinarith only [K,U',CL,S]
  have KU : k≤1 := by
    by_contra! J
    have K := mul_le_mul_of_nonneg_right (show 2≤k by omega) S.le
    nlinarith only [K,L',CU,S]
  have H : k= -1 ∨ k=0 ∨ k=1 := by omega
  change sqZ q≤sqZ (sh k q p)
  rw [sq_shear,E]
  rcases H with H|H|H <;> rw [H] <;> norm_num <;> omega

#print axioms gauss_reduced
#print axioms reduced_frame_shortest
#print axioms reduced_near_swap_terminal
end BurningVerified.Symbolic.Refute.Planar
