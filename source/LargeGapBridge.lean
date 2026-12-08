import CapacityEncoding
import Round6Theorem

namespace BurningVerified.Corridors
open BurningOrdinary BurningPartition

private def forgetRadius (m : ℕ) : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

/-- Turn actual radius lists back into the finite sets consumed by the
    corridor geometry. No duplicates or holes survive this conversion. -/
theorem large_capacity_bins (m p n : ℕ) (S : Finset (Fin m)) (D : Fin (p+1) → ℕ)
    (K : admissible p S.card n) (demand : ∀ e, (2^n)^2 ≤ D e)
    (total : ∑ e, D e ≤ m^2 - ∑ r ∈ S, capacity r) :
    ∃ O : Fin (p+1) → Finset (Fin m),
      (∀ e, Disjoint (O e) S) ∧
      (∀ e f, e ≠ f → Disjoint (O e) (O f)) ∧
      ∀ e, D e ≤ ∑ r ∈ O e, capacity r := by
  classical
  let H := S.map (forgetRadius m)
  have ch : H.card = S.card := Finset.card_map _
  have sub : H ⊆ Finset.range m := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_range.mpr r.isLt
  have weights : ∑ r ∈ H, odd r = ∑ r ∈ S, capacity r :=
    Finset.sum_map S (forgetRadius m) odd
  obtain ⟨G,P,early,last⟩ := punctured_odds_reduced H m p n D sub
    (by rwa [ch]) demand (by rwa [weights])
  have in_range : ∀ e r, r ∈ G e → r < m ∧ r ∉ H := by
    intro e r hr
    have M : r ∈ (List.ofFn G).flatten := List.mem_flatten.mpr
      ⟨G e,List.mem_ofFn.mpr ⟨e,rfl⟩,hr⟩
    have Q := (mem_stream H ∅ 0 m r).mp (P.mem_iff.mp M)
    exact ⟨by simpa using Q.2.1,Q.2.2.1⟩
  have noDup := List.nodup_flatten.mp (P.nodup_iff.mpr (stream_nodup H ∅ 0 m))
  let O : Fin (p+1) → Finset (Fin m) := fun e => Finset.univ.filter (fun r => r.val ∈ G e)
  have belongs (e : Fin (p+1)) (r : Fin m) : r ∈ O e ↔ r.val ∈ G e := by simp [O]
  refine ⟨O, ?_, ?_, ?_⟩
  · intro e
    apply Finset.disjoint_left.mpr
    intro r rO rS
    exact (in_range e r ((belongs e r).mp rO)).2 (Finset.mem_map.mpr ⟨r,rS,rfl⟩)
  · intro e f ne
    apply Finset.disjoint_left.mpr
    intro r he hf
    have pair := List.pairwise_ofFn.mp noDup.2
    rcases lt_or_gt_of_ne ne with h | h
    · exact pair h ((belongs e r).mp he) ((belongs f r).mp hf)
    · exact pair h ((belongs f r).mp hf) ((belongs e r).mp he)
  · intro e
    have nn := noDup.1 (G e) (List.mem_ofFn.mpr ⟨e,rfl⟩)
    have image : (O e).map (forgetRadius m) = (G e).toFinset := by
      ext r
      rw [Finset.mem_map,List.mem_toFinset]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact (belongs e x).mp h
      · intro hr
        let x : Fin m := ⟨r,(in_range e r hr).1⟩
        exact ⟨x,(belongs e x).mpr hr,rfl⟩
    have cap_eq : (∑ r ∈ O e, capacity r) = mass odd (G e) := by
      rw [mass_eq_toFinset _ nn,← image,Finset.sum_map]
      rfl
    rw [cap_eq]
    apply Fin.lastCases (motive:=fun e => D e ≤ mass odd (G e)) _ _ e
    · rw [last,weights]
      omega
    · intro i
      rw [early]

/-- For fixed special geometry and sufficiently large residual gaps, the
    total-capacity inequality alone is necessary and sufficient. -/
theorem large_gap_capacity_iff {h p m : ℕ} (G : Corridors (Fin h) (Fin (p+1)))
    (B : Fin m → G.Home) (S : Finset (Fin m)) (n : ℕ)
    (small : S.card ≤ h)
    (marks : ∀ a, G.InBalls B S (.inl a))
    (contact : ∀ s∈G.specialSources B S, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (K : admissible p S.card n)
    (wide : ∀ e, (2^n)^2 ≤ G.gapLength m (G.specialSources B S) [] e) :
    (∃ O, G.GeometricForm B S O) ↔
      ∑ e : Fin (p+1), G.gapLength m (G.specialSources B S) [] e ≤
        m^2 - ∑ i ∈ S, capacity i := by
  constructor
  · rintro ⟨O,F⟩
    exact G.total_gap_le_available F
  · intro budget
    obtain ⟨O,avoid,sep,ok⟩ := large_capacity_bins m p n S
      (fun e => G.gapLength m (G.specialSources B S) [] e) K wide budget
    exact ⟨O,⟨small,marks,contact,avoid,sep,ok⟩⟩

theorem large_gap_burns {h p m : ℕ} (G : Corridors (Fin h) (Fin (p+1)))
    (default : G.Vertex)
    (B : Fin m → G.Home) (S : Finset (Fin m)) (n : ℕ)
    (small : S.card ≤ h)
    (marks : ∀ a, G.InBalls B S (.inl a))
    (contact : ∀ s∈G.specialSources B S, ∃ a, Ball G.Edge s.r s.home.loc (.inl a))
    (K : admissible p S.card n)
    (wide : ∀ e, (2^n)^2 ≤ G.gapLength m (G.specialSources B S) [] e)
    (budget : ∑ e : Fin (p+1), G.gapLength m (G.specialSources B S) [] e ≤
        m^2 - ∑ i ∈ S, capacity i) :
    ∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v := by
  obtain ⟨O,F⟩ := (G.large_gap_capacity_iff B S n small marks contact K wide).mpr budget
  exact G.geometric_form_legal default B S O F

#print axioms large_capacity_bins
#print axioms large_gap_capacity_iff
#print axioms large_gap_burns
end BurningVerified.Corridors
