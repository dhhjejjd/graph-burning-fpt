import RationalBox
set_option maxHeartbeats 2600000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier

/-- No numerical level cap here. This is a termination/correctness theorem
    for bounded inputs, not a bit-complexity result. -/
def exactBandProof {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) : Option Proof :=
  if scopeCheck (n+1) base && decide (divisor a=1) then
    let B := directionBand ⟨n+1,base⟩ (denseTerms a)
    if B.empty then completeProducer ⟨n+1,base⟩
    else match B.finiteLevels with
      | none => none
      | some (lo,hi) => windowWith solve a base lo (windowCount lo hi)
  else none

theorem exactBandProof_sound {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (p : Proof) (H : exactBandProof solve a base=some p) :
    checkNumbered ⟨n+1,base⟩ p=true := by
  unfold exactBandProof at H
  split at H
  · rename_i G
    simp only [Bool.and_eq_true] at G
    have W := (scoped_exact _ _).mp G.1
    dsimp only at H
    split at H
    · exact completeProducer_sound _ W _ H
    · split at H
      · contradiction
      · exact windowWith_sound _ _ _ _ _ _ W H
  · contradiction

theorem windowChildren_bounded {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (size : ℕ) (W : wellScoped (n+1) base) (G : BoundedRelaxation ⟨n+1,base⟩) :
    ∀ c∈windowChildren a base lo size,
      c.width=n ∧ wellScoped c.width c.rows ∧ BoundedRelaxation c := by
  induction size generalizing base lo with
  | zero => simp [windowChildren]
  | succ size ih =>
    intro c C
    rcases List.mem_cons.mp C with rfl|R
    · have S : wellScoped (n+1) (activeRows a lo base) :=
        addScopedRow (addScopedRow W _ (before_scope a lo)) _ (dense_scope a)
      have T : BoundedRelaxation ⟨n+1,activeRows a lo base⟩ :=
        BoundedRelaxation.push (A:=⟨n+1,base⟩) (B:=⟨n+1,activeRows a lo base⟩)
          rfl (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) G
      exact ⟨rfl,childSystem_scoped _ _ _,child_bounded _ _ _ S T⟩
    · exact ih _ _ (addScopedRow W _ (before_scope a lo))
        (BoundedRelaxation.push (A:=⟨n+1,base⟩) (B:=⟨n+1,before a lo::base⟩)
          rfl (fun r R=>List.mem_cons_of_mem _ R) G) c R

theorem zero_rational_iff (base : List Row) (W : wellScoped 0 base) :
    RationalFeasible base ↔ ∃ xs,check ⟨0,base⟩ xs=true := by
  constructor
  · rintro ⟨v,V⟩
    refine ⟨[],(check_iff _ _).mpr ⟨rfl,?_⟩⟩
    intro r R
    have E : r.terms=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t T
      exact (Nat.not_lt_zero _) (W r R t T)
    have K := V r R
    simp only [Holds,E,lin,List.map_nil,List.sum_nil] at K
    simp only [SparseRow.holds,E,dot,List.map_nil,List.sum_nil]
    exact_mod_cast K
  · rintro ⟨xs,X⟩
    exact ⟨_,check_rational_model ⟨0,base⟩ xs X⟩

/-- The recursion is structurally on width. Every integer level in the
    exact rational projection is refuted in one fewer integer variable. -/
def proveDim (choose : (n : ℕ)→List Row→Fin (n+1)→ℤ) :
    ℕ→List Row→Option Proof
  | 0,base => if scopeCheck 0 base then completeProducer ⟨0,base⟩ else none
  | n+1,base => exactBandProof (fun c=>proveDim choose n c.rows) (choose n base) base

theorem proveDim_sound (choose : (n : ℕ)→List Row→Fin (n+1)→ℤ)
    (n : ℕ) (base : List Row) (p : Proof) (H : proveDim choose n base=some p) :
    checkNumbered ⟨n,base⟩ p=true := by
  cases n with
  | zero =>
    unfold proveDim at H
    split at H
    · rename_i S
      exact completeProducer_sound _ ((scoped_exact _ _).mp S) _ H
    · contradiction
  | succ n => exact exactBandProof_sound _ _ _ _ H

theorem proveDim_complete (choose : (n : ℕ)→List Row→Fin (n+1)→ℤ)
    (V : ∀ n base,divisor (choose n base)=1)
    (n : ℕ) (base : List Row) (W : wellScoped n base)
    (G : BoundedRelaxation ⟨n,base⟩) (N : ¬∃ xs,check ⟨n,base⟩ xs=true) :
    ∃ p,proveDim choose n base=some p := by
  induction n generalizing base with
  | zero =>
    obtain ⟨p,P⟩ := (completeProducer_exact ⟨0,base⟩ W).mpr (fun Y=>N ((zero_rational_iff _ W).mp Y))
    exact ⟨p,by simp [proveDim,(scoped_exact _ _).mpr W,P]⟩
  | succ n ih =>
    let a := choose n base
    let A : Numbered := ⟨n+1,base⟩
    let B := directionBand A (denseTerms a)
    have Guard : (scopeCheck (n+1) base && decide (divisor a=1))=true := by
      simp [(scoped_exact _ _).mpr W,a,V]
    have P : divisor a=1 := V n base
    change ∃ p,exactBandProof (fun c=>proveDim choose n c.rows) a base=some p
    by_cases F : B.empty=true
    · have Y : ¬RationalFeasible base := by
        rintro ⟨v,T⟩
        exact ((RationalBand.empty_exact B).mp F)
          ⟨_,(directionBand_exact A _ W (dense_scope a) _).mpr ⟨v,T,rfl⟩⟩
      obtain ⟨p,K⟩ := (completeProducer_exact A W).mpr Y
      exact ⟨p,by simp [exactBandProof,Guard,show (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=true from F,show completeProducer ⟨n+1,base⟩=some p from K]⟩
    · have F' : B.empty=false := Bool.eq_false_iff.mpr F
      obtain ⟨lo,hi,E⟩ := bounded_finiteLevels A _ G W (dense_scope a) F'
      have K := B.gap_count lo hi E F'
      obtain ⟨L,U⟩ := band_tails a base lo hi W (by omega) E
      have S (c : Numbered) (C : c∈windowChildren a base lo (windowCount lo hi)) :
          ∃ p,proveDim choose n c.rows=some p ∧ checkNumbered c p=true := by
        obtain ⟨D,Q,H⟩ := windowChildren_bounded a base lo _ W G c C
        have J : ⟨n,c.rows⟩=c := by cases c; cases D; rfl
        have R : ¬∃ xs,check c xs=true := fun L=>N
          ((complete_band_model_iff a base P W F' lo hi E).mpr ⟨c,C,L⟩)
        obtain ⟨p,T⟩ := ih c.rows (D ▸ Q) (J.symm ▸ H) (J.symm ▸ R)
        exact ⟨p,T,J ▸ proveDim_sound choose n c.rows p T⟩
      obtain ⟨p,R,_⟩ := windowWith_total (fun c=>proveDim choose n c.rows) a base lo _ W P L U S
      exact ⟨p,by simp [exactBandProof,Guard,
        show (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false from F',
        show (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi) from E,R]⟩

def firstAxis (n : ℕ) (_ : List Row) (i : Fin (n+1)) : ℤ :=
  if i.val=0 then 1 else 0

theorem firstAxis_primitive (n : ℕ) (base : List Row) : divisor (firstAxis n base)=1 := by
  have H := divisor_dvd_coeff (firstAxis n base) ⟨0,Nat.zero_lt_succ _⟩
  have J : ((divisor (firstAxis n base):ℕ):ℤ)∣(1:ℤ) := by simpa [firstAxis] using H
  exact Nat.dvd_one.mp (by exact_mod_cast J)

def dimensionalProof (A : Numbered) : Option Proof := proveDim firstAxis A.width A.rows

theorem dimensionalProof_sound (A : Numbered) (p : Proof) (H : dimensionalProof A=some p) :
    checkNumbered A p=true := by
  cases A with
  | mk w rs => exact proveDim_sound firstAxis w rs p H

theorem dimensionalProof_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (B : BoundedRelaxation A) :
    (∃ p,dimensionalProof A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (dimensionalProof_sound A p P)
  · intro N
    cases A with
    | mk w rs => exact proveDim_complete firstAxis firstAxis_primitive w rs W B N

#print axioms dimensionalProof_sound
#print axioms dimensionalProof_exact
end BurningVerified.Symbolic.Refute.Transport
