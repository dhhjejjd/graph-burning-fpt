import AdaptiveNormal
set_option maxHeartbeats 2400000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem normalBand_nonempty {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) :
    (normalBand base a).empty=false := by
  rcases F with ⟨v,V⟩
  cases T : (normalBand base a).empty with
  | false => rfl
  | true =>
    have G := (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨v,V,rfl⟩
    exact (((RationalBand.empty_exact _).mp T) ⟨_,G⟩).elim

theorem normalBand_bounds {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base)
    (G : BoundedRelaxation ⟨n+1,base⟩) :
    ∃ l u, (normalBand base a).lower=some l ∧ (normalBand base a).upper=some u ∧ l≤u := by
  let B := normalBand base a
  have H := normalBand_nonempty a base W F
  obtain ⟨lo,hi,E⟩ := bounded_finiteLevels ⟨n+1,base⟩ _ G W (dense_scope a) H
  obtain ⟨l,u,L,U,_,_⟩ := (B.finiteLevels_spec lo hi).mp E
  obtain ⟨v,V⟩ := F
  have X : B.Contains (lin v (denseTerms a)) :=
    (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨v,V,rfl⟩
  exact ⟨l,u,L,U,(X.2.1 _ L).trans (X.2.2 _ U)⟩

theorem normalBand_constant_iff {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base)
    (G : BoundedRelaxation ⟨n+1,base⟩) (q : ℚ) :
    ((normalBand base a).lower=some q ∧ (normalBand base a).upper=some q) ↔
      ∀ v,System v base → lin v (denseTerms a)=q := by
  let B := normalBand base a
  have E := normalBand_nonempty a base W F
  have T := B.consistent E
  constructor
  · rintro ⟨L,U⟩ v V
    have X : B.Contains (lin v (denseTerms a)) :=
      (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mpr ⟨v,V,rfl⟩
    exact le_antisymm (X.2.2 _ U) (X.2.1 _ L)
  · intro H
    obtain ⟨l,u,L,U,K⟩ := normalBand_bounds a base W F G
    have reach (x : ℚ) (A : l≤x) (C : x≤u) : x=q := by
      change B.lower=some l at L
      change B.upper=some u at U
      have X : B.Contains x := by simp [RationalBand.Contains,T,L,U,A,C]
      obtain ⟨v,V,J⟩ := (directionBand_exact ⟨n+1,base⟩ _ W (dense_scope a) _).mp X
      exact J.symm.trans (H v V)
    exact ⟨(reach l le_rfl K) ▸ L,(reach u K le_rfl) ▸ U⟩

theorem constant_window_le_one (q : ℚ) : windowCount (ceilR q) q.floor≤1 := by
  have T : (q.floor:ℚ)≤(ceilR q:ℚ) := (floorR_sandwich q).1.trans (ceilR_sandwich q).2
  have I : q.floor≤ceilR q := by exact_mod_cast T
  unfold windowCount
  omega

theorem constant_window_zero (q : ℚ) (H : ∀ k : ℤ,(k:ℚ)≠q) :
    windowCount (ceilR q) q.floor=0 := by
  have T : (q.floor:ℚ)<(ceilR q:ℚ) :=
    lt_of_le_of_ne (floorR_sandwich q).1 (H q.floor) |>.trans_le (ceilR_sandwich q).2
  have I : q.floor<ceilR q := by exact_mod_cast T
  unfold windowCount
  omega

theorem normalScore_constant {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base)
    (G : BoundedRelaxation ⟨n+1,base⟩) (q : ℚ)
    (H : ∀ v,System v base → lin v (denseTerms a)=q) :
    normalScore base a=some (windowCount (ceilR q) q.floor,0) := by
  obtain ⟨L,U⟩ := (normalBand_constant_iff a base W F G q).mpr H
  simp [normalScore,bandScore_bounded _ q q (normalBand_nonempty a base W F) L U]

theorem lin_dense {n : ℕ} (a : Fin n→ℤ) (v : ℕ→ℚ) :
    lin v (denseTerms a)=qform a (fun i=>v i.val) := by
  simp [lin,denseTerms,qform,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem normalized_row {n : ℕ} (r : Row) (v : ℕ→ℚ) (S : ∀ t∈r.terms,t.1<n+1) :
    lin v r.terms=(divisor (coeffOf (n+1) r.terms):ℚ)*
      lin v (denseTerms (primitiveNormal (coeffOf (n+1) r.terms))) := by
  rw [sparse_lin r.terms S,lin_dense]
  simp only [qform,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := coeffOf (n+1) r.terms
  have E : a i=(divisor a:ℤ)*primitiveNormal a i := by
    simpa only [form_basis] using divide_form a (Pi.single i 1)
  have C : (a i:ℚ)=(divisor a:ℚ)*(primitiveNormal a i:ℚ) := by exact_mod_cast E
  change (a i:ℚ)*v i.val=_
  change (a i:ℚ)*v i.val=(divisor a:ℚ)*((primitiveNormal a i:ℚ)*v i.val)
  rw [← mul_assoc,← C]

theorem tight_row_candidate {n : ℕ} (base : List Row) (r : Row)
    (R : r∈base) (W : wellScoped (n+1) base)
    (N : ∃ i,coeffOf (n+1) r.terms i≠0)
    (H : ∀ v,System v base → lin v r.terms=(r.rhs:ℚ)) :
    ∃ a∈candidates n base, ∃ q : ℚ, ∀ v,System v base → lin v (denseTerms a)=q := by
  let z := coeffOf (n+1) r.terms
  let a := primitiveNormal z
  obtain ⟨i,I⟩ := N
  refine ⟨a,List.mem_append_left _ (List.mem_filterMap.mpr ⟨r,R,rowCandidate_some n r i I⟩),
    (r.rhs:ℚ)/(divisor z:ℚ),?_⟩
  intro v V
  have D : (0:ℚ)<divisor z := by exact_mod_cast divisor_pos_of_nonzero z ⟨i,I⟩
  have E := (H v V).symm.trans (normalized_row (n:=n) r v (W r R))
  apply (eq_div_iff D.ne').mpr
  rw [mul_comm]
  exact E.symm

/-- When some candidate is constant, the selected direction either has
    no integer levels, or is itself constant and has just one level. -/
theorem adaptive_tight_or_zero {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (G : BoundedRelaxation ⟨n+1,base⟩)
    (H : ∃ a∈firstAxis n base::candidates n base, ∃ q : ℚ,
      ∀ v,System v base → lin v (denseTerms a)=q) :
    ∃ l u, (normalBand base (adaptive n base)).lower=some l ∧
      (normalBand base (adaptive n base)).upper=some u ∧
      (windowCount (ceilR l) u.floor=0 ∨
        windowCount (ceilR l) u.floor=1 ∧ l=u) := by
  obtain ⟨a,A,q,Q⟩ := H
  have E := normalScore_constant a base W F G q Q
  let c := adaptive n base
  obtain ⟨l,u,L,U,J⟩ := normalBand_bounds c base W F G
  have S : normalScore base c=some (windowCount (ceilR l) u.floor,u-l) :=
    bandScore_bounded _ l u (normalBand_nonempty c base W F) L U
  have P := adaptive_optimal n base a A
  change scoreLE (normalScore base c) (normalScore base a)=true at P
  rw [S,E] at P
  simp only [scoreLE,decide_eq_true_eq] at P
  have K := constant_window_le_one q
  refine ⟨l,u,L,U,?_⟩
  rcases P with P|⟨P,T⟩
  · left; omega
  · by_cases D : windowCount (ceilR l) u.floor=0
    · exact Or.inl D
    · exact Or.inr ⟨by omega, by linarith⟩

theorem adaptive_fractional_zero {n : ℕ} (base : List Row)
    (W : wellScoped (n+1) base) (F : RationalFeasible base) (G : BoundedRelaxation ⟨n+1,base⟩)
    (H : ∃ a∈firstAxis n base::candidates n base, ∃ q : ℚ,
      (∀ k : ℤ,(k:ℚ)≠q) ∧ ∀ v,System v base → lin v (denseTerms a)=q) :
    ∃ l u, (normalBand base (adaptive n base)).lower=some l ∧
      (normalBand base (adaptive n base)).upper=some u ∧ windowCount (ceilR l) u.floor=0 := by
  obtain ⟨a,A,q,J,Q⟩ := H
  have E := normalScore_constant a base W F G q Q
  rw [constant_window_zero q J] at E
  let c := adaptive n base
  obtain ⟨l,u,L,U,K⟩ := normalBand_bounds c base W F G
  have S : normalScore base c=some (windowCount (ceilR l) u.floor,u-l) :=
    bandScore_bounded _ l u (normalBand_nonempty c base W F) L U
  have P := adaptive_optimal n base a A
  change scoreLE (normalScore base c) (normalScore base a)=true at P
  rw [S,E] at P
  simp only [scoreLE,decide_eq_true_eq] at P
  exact ⟨l,u,L,U,by omega⟩

#print axioms adaptive_tight_or_zero
#print axioms adaptive_fractional_zero
end BurningVerified.Symbolic.Refute.Transport
