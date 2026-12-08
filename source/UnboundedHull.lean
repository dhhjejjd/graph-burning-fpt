import HullObstruction
set_option maxHeartbeats 3200000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem projected_constant_endpoints {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (q : ℚ)
    (H : ∀ v,System v base → lin v (denseTerms a)=q) :
    (normalBand base a).lower=some q ∧ (normalBand base a).upper=some q := by
  let B := normalBand base a
  have T (x : ℚ) : B.Contains x ↔ x=q := by
    constructor
    · intro X
      obtain ⟨v,V,E⟩ := (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) x).mp X
      exact E.symm.trans (H v V)
    · rintro rfl
      obtain ⟨v,V⟩ := F
      exact (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨v,V,H v V⟩
  obtain ⟨lo,hi,E⟩ := RationalBand.bounded_endpoints B |q|
    (fun x X=>by rw [(T x).mp X]) ⟨q,(T q).mpr rfl⟩
  obtain ⟨l,u,L,U,_,_⟩ := (B.finiteLevels_spec lo hi).mp E
  have X := (T q).mpr rfl
  have P : l≤q := X.2.1 _ L
  have Q : q≤u := X.2.2 _ U
  have Reach (s : ℚ) (M : l≤s) (N : s≤u) : s=q := by
    apply (T s).mp
    simp [RationalBand.Contains,X.1,L,U,M,N]
  exact ⟨(Reach l le_rfl (P.trans Q)) ▸ L,(Reach u (P.trans Q) le_rfl) ▸ U⟩

theorem adaptive_hull_window {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (N : HullIntegerFree base) :
    ∃ l u, (normalBand base (adaptive n base)).lower=some l ∧
      (normalBand base (adaptive n base)).upper=some u ∧
      (windowCount (ceilR l) u.floor=0 ∨
        windowCount (ceilR l) u.floor=1 ∧ l=u) := by
  obtain ⟨r,R,T,I⟩ := hull_free_has_tight (n+1) base W F N
  obtain ⟨d,D,q,Q⟩ := tight_row_candidate base r R W I T
  obtain ⟨DL,DU⟩ := projected_constant_endpoints d base W F q Q
  have C : normalScore base d=some (windowCount (ceilR q) q.floor,0) := by
    simp [normalScore,bandScore_bounded _ q q (normalBand_nonempty d base W F) DL DU]
  let a := adaptive n base
  let A := normalBand base a
  have E : A.empty=false := normalBand_nonempty a base W F
  have S := adaptive_optimal n base d (List.mem_cons_of_mem _ D)
  rw [C] at S
  change scoreLE (bandScore A) (some (windowCount (ceilR q) q.floor,0))=true at S
  cases L : A.lower with
  | none => simp [bandScore,E,L,scoreLE] at S
  | some l =>
    cases U : A.upper with
    | none => simp [bandScore,E,L,U,scoreLE] at S
    | some u =>
      have G := constant_window_le_one q
      obtain ⟨p,P⟩ := F
      have X : A.Contains (lin p (denseTerms a)) :=
        (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨p,P,rfl⟩
      have B : l≤u := (X.2.1 _ L).trans (X.2.2 _ U)
      simp only [bandScore,E,Bool.false_eq_true,if_false,L,U,scoreLE,decide_eq_true_eq] at S
      refine ⟨l,u,rfl,rfl,?_⟩
      rcases S with H|⟨H,Z⟩
      · left; omega
      · by_cases H' : windowCount (ceilR l) u.floor=0
        · exact Or.inl H'
        · exact Or.inr ⟨by omega, by linarith⟩

/-- Even when the original polyhedron is unbounded, a lattice-free affine hull
    guarantees that this implementation only explores a single chain. -/
theorem adaptive_hull_no_boundedness (w : ℕ) (base : List Row)
    (W : wellScoped w base) (F : RationalFeasible base) (N : HullIntegerFree base) :
    ∃ p,adaptiveProof ⟨w,base⟩=some p ∧ checkNumbered ⟨w,base⟩ p=true ∧
      (proofShape p).nodes≤3+w*(base.length+w+5) ∧ (proofShape p).leaves≤2*w := by
  induction w generalizing base with
  | zero =>
    obtain ⟨r,_,_,i,_⟩ := hull_free_has_tight 0 base W F N
    exact i.elim0
  | succ n ih =>
    let a := adaptive n base
    let D := normalBand base a
    let solve : Numbered→Option Proof := fun c=>proveDim adaptive n c.rows
    obtain ⟨l,u,L,U,E⟩ := adaptive_hull_window base W F N
    let lo := ceilR l
    let hi := u.floor
    have EL : D.finiteLevels=some (lo,hi) := (D.finiteLevels_spec _ _).mpr ⟨l,u,L,U,rfl,rfl⟩
    have EF : D.empty=false := normalBand_nonempty a base W F
    have EL' : (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi) := EL
    have EF' : (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false := EF
    have WS : scopeCheck (n+1) base=true := (scoped_exact _ _).mpr W
    have P : divisor a=1 := adaptive_primitive n base
    have J := D.gap_count lo hi EL EF
    obtain ⟨A,B⟩ := band_tails a base lo hi W (by omega) EL
    have Lift (p : Proof) (Q : windowWith solve a base lo (windowCount lo hi)=some p) :
        adaptiveProof ⟨n+1,base⟩=some p := by
      change exactBandProof solve a base=some p
      simp [exactBandProof,WS,P,EL',EF',Q]
    rcases E with Zero|⟨One,H⟩
    · have Z : windowCount lo hi=0 := Zero
      rw [Z] at B
      obtain ⟨p,Q,C⟩ := windowWith_total solve a base lo 0 W P A B (by simp [windowChildren])
      have Lp := Lift p (by rwa [Z])
      obtain ⟨NP,LP⟩ := zero_window_three_nodes _ _ _ _ _ Q
      exact ⟨p,Lp,C,by omega,by omega⟩
    · subst u
      have Z : windowCount lo hi=1 := One
      rw [Z] at B
      let child := childSystem a lo (activeRows a lo base)
      have K (v : ℕ→ℚ) (V : System v base) : lin v (denseTerms a)=(lo:ℚ) := by
        have X := (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨v,V,rfl⟩
        have Y := le_antisymm (X.2.2 _ U) (X.2.1 _ L)
        change _=(ceilR l:ℚ)
        rw [one_const_window_eq l One]
        exact Y
      have CF : RationalFeasible child.rows := by
        obtain ⟨v,V⟩ := F
        exact active_child_feasible a P lo base W v V (K v V)
      have CN : HullIntegerFree child.rows := child_hull_free_of_parent a lo base W CF N
      obtain ⟨q,Q,CQ,NQ,LQ⟩ := ih child.rows (childSystem_scoped _ _ _) CF CN
      have T : ∀ c∈windowChildren a base lo 1,∃ p,solve c=some p ∧ checkNumbered c p=true := by
        intro c CC
        have D : c=child := by simpa [windowChildren,child] using CC
        subst c
        exact ⟨q,Q,CQ⟩
      obtain ⟨p,PP,CP⟩ := windowWith_total solve a base lo 1 W P A B T
      obtain ⟨z,zp,NP,LP⟩ := one_window_counts _ _ _ _ _ PP
      have qz : q=z := Option.some.inj (Q.symm.trans zp)
      subst z
      have Lp := Lift p (by rwa [Z])
      rw [show child.rows.length=base.length+2 from child_active_row_count _ _ _] at NQ
      refine ⟨p,Lp,CP,?_,by omega⟩
      rw [NP,Nat.succ_mul]
      have Eq : base.length+2+n+5=base.length+(n+1)+5+1 := by omega
      rw [Eq,Nat.mul_add,Nat.mul_one] at NQ
      omega

#print axioms adaptive_hull_no_boundedness
end BurningVerified.Symbolic.Refute.Transport
