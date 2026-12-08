import TightScore
set_option maxHeartbeats 2300000

namespace BurningVerified.Symbolic.Refute.Fourier

def Tight (base : List Row) (r : Row) : Prop :=
  ∀ v,System v base → lin v r.terms=(r.rhs:ℚ)

def blend (p q : ℕ→ℚ) (t : ℚ) : ℕ→ℚ := fun i=>(1-t)*p i+t*q i

theorem lin_blend (ts : List (Term ℕ)) (p q : ℕ→ℚ) (t : ℚ) :
    lin (blend p q t) ts=(1-t)*lin p ts+t*lin q ts := by
  induction ts with
  | nil => simp [lin]
  | cons a ts ih =>
    change (a.2:ℚ)*((1-t)*p a.1+t*q a.1)+lin (blend p q t) ts=
      (1-t)*((a.2:ℚ)*p a.1+lin p ts)+t*((a.2:ℚ)*q a.1+lin q ts)
    rw [ih]
    ring

theorem midpoint_model (base : List Row) (p q : ℕ→ℚ)
    (P : System p base) (Q : System q base) : System (blend p q (1/2)) base := by
  intro r R
  have A := P r R
  have B := Q r R
  unfold Holds at A B ⊢
  rw [lin_blend]
  linarith

theorem strict_point_targets (base targets : List Row)
    (S : ∀ r∈targets,r∈base) (F : RationalFeasible base) :
    ∃ v,System v base ∧ ∀ r∈targets,¬Tight base r → lin v r.terms<(r.rhs:ℚ) := by
  classical
  induction targets with
  | nil =>
    obtain ⟨v,V⟩ := F
    exact ⟨v,V,by simp⟩
  | cons r rs ih =>
    obtain ⟨p,P,J⟩ := ih (fun x X=>S x (List.mem_cons_of_mem _ X))
    by_cases H : Tight base r
    · refine ⟨p,P,?_⟩
      intro x X N
      rcases List.mem_cons.mp X with rfl|X
      · exact (N H).elim
      · exact J x X N
    · unfold Tight at H
      push Not at H
      obtain ⟨q,Q,C⟩ := H
      refine ⟨blend p q (1/2),midpoint_model base p q P Q,?_⟩
      intro x X N
      rw [lin_blend]
      have A := P x (S x X)
      have B := Q x (S x X)
      unfold Holds at A B
      rcases List.mem_cons.mp X with rfl|X
      · have D := lt_of_le_of_ne B C
        linarith
      · have D := J x X N
        linarith

/-- One point simultaneously strict at all rows not tight on the polyhedron.
    Applicable to every finite rational nonempty system, including unbounded ones. -/
theorem strict_point (base : List Row) (F : RationalFeasible base) :
    ∃ v,System v base ∧ ∀ r∈base,¬Tight base r → lin v r.terms<(r.rhs:ℚ) :=
  strict_point_targets base base (fun _ R=>R) F

def TightHull (base : List Row) (x : ℕ→ℚ) : Prop :=
  ∀ r∈base,Tight base r → lin x r.terms=(r.rhs:ℚ)

def AllAffineEqualities (base : List Row) (x : ℕ→ℚ) : Prop :=
  ∀ ts : List (Term ℕ), ∀ q : ℚ,
    (∀ v,System v base → lin v ts=q) → lin x ts=q

theorem step_one_row (r : Row) (p q : ℕ→ℚ)
    (X : lin p r.terms<(r.rhs:ℚ)) :
    ∃ δ : ℚ,0<δ ∧ ∀ t,0≤t → t≤δ → Holds (blend p q t) r := by
  let s := lin p r.terms
  let d := lin q r.terms-s
  have S : s<(r.rhs:ℚ) := X
  by_cases D : d≤0
  · refine ⟨1,by norm_num,?_⟩
    intro t T _
    unfold Holds
    rw [lin_blend]
    have H := mul_nonpos_of_nonneg_of_nonpos T D
    change t*(lin q r.terms-s)≤0 at H
    dsimp [s] at H S
    nlinarith
  · have G : 0<d+1 := by linarith
    let δ := ((r.rhs:ℚ)-s)/(d+1)
    have E : 0<δ := div_pos (sub_pos.mpr S) G
    refine ⟨δ,E,?_⟩
    intro t T J
    have A := (le_div_iff₀ G).mp J
    unfold Holds
    rw [lin_blend]
    change t*(d+1)≤(r.rhs:ℚ)-s at A
    change t*(lin q r.terms-s+1)≤(r.rhs:ℚ)-s at A
    dsimp [s] at A
    nlinarith

theorem step_targets (base targets : List Row) (p x : ℕ→ℚ)
    (S : ∀ r∈targets,r∈base) (P : System p base)
    (T : ∀ r∈base,¬Tight base r → lin p r.terms<(r.rhs:ℚ))
    (X : TightHull base x) :
    ∃ δ : ℚ,0<δ ∧ ∀ t,0≤t → t≤δ → System (blend p x t) targets := by
  classical
  induction targets with
  | nil => exact ⟨1,by norm_num,by simp [System]⟩
  | cons r rs ih =>
    obtain ⟨e,E,J⟩ := ih (fun y Y=>S y (List.mem_cons_of_mem _ Y))
    have R : r∈base := S _ (by simp)
    by_cases C : Tight base r
    · refine ⟨e,E,?_⟩
      intro t A B y Y
      rcases List.mem_cons.mp Y with rfl|Y
      · unfold Holds
        rw [lin_blend,C p P,X _ R C]
        linarith
      · exact J t A B y Y
    · obtain ⟨δ,D,K⟩ := step_one_row r p x (T r R C)
      refine ⟨min e δ,lt_min E D,?_⟩
      intro t A B y Y
      rcases List.mem_cons.mp Y with rfl|Y
      · exact K t A (B.trans (min_le_right _ _))
      · exact J t A (B.trans (min_le_left _ _)) y Y

/-- A model of all globally tight rows lies in every affine equality of
    the original feasible set. The proof constructs a positive step from
    a simultaneously strict point in its direction. -/
theorem tightHull_exact (base : List Row) (F : RationalFeasible base) (x : ℕ→ℚ) :
    TightHull base x ↔ AllAffineEqualities base x := by
  constructor
  · intro H ts q Q
    obtain ⟨p,P,T⟩ := strict_point base F
    obtain ⟨δ,D,K⟩ := step_targets base base p x (fun _ R=>R) P T H
    have V := Q _ (K δ D.le le_rfl)
    rw [lin_blend,Q p P] at V
    have J : δ*(lin x ts-q)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left D.ne')
  · intro H r _ T
    exact H r.terms r.rhs T

#print axioms strict_point
#print axioms tightHull_exact
end BurningVerified.Symbolic.Refute.Fourier
