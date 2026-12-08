import AuxCompile
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

theorem windowChildren_negative {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (sz : ℕ)
    (W : wellScoped (n+1) base) (N : ¬∃ xs,check ⟨n+1,base⟩ xs=true) :
    ∀ c∈windowChildren a base lo sz, ¬∃ xs,check c xs=true := by
  induction sz generalizing lo base with
  | zero => simp [windowChildren]
  | succ sz ih =>
    intro c C
    rcases List.mem_cons.mp C with rfl|C
    · rintro ⟨xs,X⟩
      have B : wellScoped (n+1) (activeRows a lo base) :=
        addScopedRow (addScopedRow W _ (before_scope a lo)) _ (dense_scope a)
      have Y := recoverModel_checked a lo (activeRows a lo base) B xs X
      exact N ⟨_,restrict_integer (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) Y⟩
    · apply ih (before a lo::base) (lo+1) (addScopedRow W _ (before_scope a lo)) _ c C
      rintro ⟨xs,X⟩
      exact N ⟨xs,restrict_integer (fun r R=>List.mem_cons_of_mem _ R) X⟩

theorem chartChildren_contract {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (S : checkSimplexBox base C=true) (N : ¬∃ xs,check ⟨n+1,base⟩ xs=true) :
    ∀ M∈chartChildren base C a,
      M.width=n ∧ wellScoped M.width M.rows ∧ BoundedRelaxation M ∧ ¬∃ xs,check M xs=true := by
  simp only [checkSimplexBox,Bool.and_eq_true] at S
  have W := (scoped_exact _ _).mp S.1.1.1
  have B := checked_bound_relaxation base C S.1.1.2
  intro M D
  have ⟨k,K,L⟩ := windowChildren_bounded _ _ _ _ W B M D
  exact ⟨k,K,L,windowChildren_negative _ _ _ _ W N M D⟩

def IntegerWidthAtMost {n : ℕ} (base : List Row) (T : ℕ) : Prop :=
  ∃ a : Fin n→ℤ,(∃ i,a i≠0) ∧ ∀ v w : ℕ→ℚ, System v base → System w base →
    |qdotN (castNormal a) (fun i=>v i.val)-qdotN (castNormal a) (fun i=>w i.val)|≤(T:ℚ)

theorem simplex_width_enters_aux {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (S : checkSimplexBox base C=true) (W : IntegerWidthAtMost (n:=n+1) base T) :
    ∃ a,checkAuxDirection C a T=true := by
  obtain ⟨a,⟨i,I⟩,H⟩ := W
  have X := width_to_aux base C S (castNormal a) T H
  exact ⟨a,Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true I⟩,
    List.all_eq_true.mpr (fun j _=>decide_eq_true (X j))⟩⟩

/-- Conditional only on a flat-direction bound, real chart and oracle availability.
    Every returned proof is independently checked, even for arbitrary oracles. -/
theorem auxPureRefute_total {n : ℕ} (oracle : Numbered→Option (List ℤ)) (leaf : Numbered→Option (List Use))
    (solve : Numbered→Option Proof) (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ)
    (S : checkSimplexBox base C=true) (W : IntegerWidthAtMost (n:=n+1) base T)
    (N : ¬∃ xs,check ⟨n+1,base⟩ xs=true)
    (O : ∀ A∈allAuxMatrices C T, (∃ xs,check A xs=true) →
      ∃ xs, oracle A=some xs ∧ check A xs=true)
    (F : ∀ A, wellScoped A.width A.rows → ¬RationalFeasible A.rows →
      ∃ us,leaf A=some us ∧ checkNumbered A (.close us)=true)
    (K : ∀ A, A.width=n → wellScoped A.width A.rows → BoundedRelaxation A → (¬∃ xs,check A xs=true) →
      ∃ p,solve A=some p ∧ checkNumbered A p=true ∧ purePlanarTree p=true) :
    ∃ p,auxPureRefute oracle leaf solve base C T=some p ∧
      checkNumbered ⟨n+1,base⟩ p=true ∧ purePlanarTree p=true := by
  obtain ⟨a,P⟩ := proposeAuxDirection_complete oracle C T O (simplex_width_enters_aux base C T S W)
  have D := proposeAuxDirection_sound oracle C T a P
  have L (A : Numbered) (M : A∈chartChildren base C a) :
      ∃ p,solve A=some p ∧ checkNumbered A p=true ∧ purePlanarTree p=true := by
    obtain ⟨X,Y,Z,U⟩ := chartChildren_contract base C a S N A M
    exact K A X Y Z U
  obtain ⟨p,E⟩ := chartPureCompile_total leaf solve base C a T S D F L
  have G : auxPureRefute oracle leaf solve base C T=some p := by
    simp [auxPureRefute,P,E,Bind.bind,Option.bind]
  exact ⟨p,G,auxPureRefute_sound oracle leaf solve base C T p G⟩

#print axioms auxPureRefute_total
end BurningVerified.Symbolic.Refute.Transport
