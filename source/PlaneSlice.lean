import RationalSliceForward
import AdaptiveClose
set_option maxHeartbeats 2800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem width_one_gap (base : List Row) (W : wellScoped 1 base)
    (F : RationalFeasible base) (G : BoundedRelaxation ⟨1,base⟩)
    (N : ¬∃ xs,check ⟨1,base⟩ xs=true) :
    ∃ k : ℤ,∀ v,System v base → (k:ℚ)<v 0 ∧ v 0<(k:ℚ)+1 := by
  let A : Numbered := ⟨1,base⟩
  let B := scalarBand 0 base
  have S : Fits [0] base := by
    intro r R t T
    have H := W r R t T
    have J : t.1=0 := by omega
    simp [J]
  have X (v : ℕ→ℚ) (V : System v base) : B.Contains (v 0) :=
    (scalarBand_exact _ _ S _).mpr V
  obtain ⟨b,_,Bound⟩ := G
  have T (z : ℚ) (Z : B.Contains z) : |z|≤b :=
    Bound (fun _=>z) ((scalarBand_exact _ _ S _).mp Z) 0 (show 0<1 by decide)
  have Ex : ∃ z,B.Contains z := by obtain ⟨v,V⟩ := F; exact ⟨v 0,X v V⟩
  have E : B.empty=false := by
    cases R : B.empty with
    | false => rfl
    | true => exact (((RationalBand.empty_exact B).mp R) Ex).elim
  obtain ⟨l,u,Y⟩ := RationalBand.bounded_endpoints B b T Ex
  have O : ¬l≤u := by
    intro L
    have K := (B.finiteLevels_exact l u Y (B.consistent E) l).mpr ⟨le_rfl,L⟩
    have V : System (fun _=>(l:ℚ)) base := (scalarBand_exact _ _ S _).mp K
    apply N
    refine ⟨[l],(check_iff A _).mpr ⟨rfl,?_⟩⟩
    intro r R
    have H : System (fun i=>(modelVal [l] i:ℚ)) base := by
      apply (scalarBand_exact _ _ S _).mp
      simpa [modelVal] using K
    have T' := H r R
    unfold Holds at T'
    rw [lin_int] at T'
    change dot (modelVal [l]) r.terms≤r.rhs
    exact_mod_cast T'
  have U : u=l-1 := (B.gap_count l u Y E).resolve_right O
  refine ⟨u,fun v V=>?_⟩
  have J := B.finiteLevels_tails l u Y (X v V)
  have C : (l:ℚ)-1=(u:ℚ) := by exact_mod_cast U.symm
  exact ⟨C ▸ J.1,J.2⟩

def planeSliceProof (a : Fin 2→ℤ) (k : ℤ) (base : List Row) : Option Proof :=
  let A : Numbered := ⟨2,activeRows a k base⟩
  (completeProducer A).orElse (fun _=>proposeDirection A (chart a 0))

theorem planeSlice_sound (a : Fin 2→ℤ) (k : ℤ) (base : List Row)
    (W : wellScoped 2 base) (p : Proof) (H : planeSliceProof a k base=some p) :
    checkNumbered ⟨2,activeRows a k base⟩ p=true := by
  have S : wellScoped 2 (activeRows a k base) :=
    addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  unfold planeSliceProof at H
  dsimp only at H
  cases K : completeProducer ⟨2,activeRows a k base⟩ with
  | none => exact proposeDirection_sound _ _ _ (by simpa [K] using H)
  | some q =>
    have J : q=p := by simpa [K] using H
    subst p
    exact completeProducer_sound _ S _ K

theorem active_implies_level (a : Fin 2→ℤ) (k : ℤ) (base : List Row) (v : ℕ→ℚ)
    (V : System v (activeRows a k base)) : lin v (denseTerms a)=(k:ℚ) := by
  have A := V (low (denseTerms a) k) (by simp [activeRows])
  have B := V (before a k) (by simp [activeRows])
  exact le_antisymm A ((before_rat a k v).mp B)

theorem planeSlice_complete (a : Fin 2→ℤ) (aP : divisor a=1) (k : ℤ) (base : List Row)
    (W : wellScoped 2 base) (G : BoundedRelaxation ⟨2,base⟩)
    (N : ¬∃ xs,check ⟨2,activeRows a k base⟩ xs=true) :
    ∃ p,planeSliceProof a k base=some p := by
  let rs := activeRows a k base
  let A : Numbered := ⟨2,rs⟩
  have S : wellScoped 2 rs := addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  cases R : completeProducer A with
  | some p => exact ⟨p,by simp [planeSliceProof,A,rs] at R ⊢; simp [R]⟩
  | none =>
    have F : RationalFeasible rs := by
      by_contra H
      obtain ⟨p,P⟩ := (completeProducer_exact A S).mpr H
      simp [R] at P
    have B : BoundedRelaxation A :=
      BoundedRelaxation.push (A:=⟨2,base⟩) (B:=A) rfl
        (fun r H=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ H)) G
    have D : BoundedRelaxation (childSystem a k rs) := child_bounded a k rs S B
    have M : RationalFeasible (childSystem a k rs).rows := by
      obtain ⟨v,V⟩ := F
      exact ⟨_,child_rational_push a aP k rs S v V (active_implies_level a k base v V)⟩
    have X : ¬∃ ys,check (childSystem a k rs) ys=true := by
      rintro ⟨ys,Y⟩
      exact N ⟨_,recoverModel_checked a k rs S ys Y⟩
    obtain ⟨j,J⟩ := width_one_gap (childSystem a k rs).rows (childSystem_scoped _ _ _) M D X
    have C : ∀ t∈chart a 0,t.1<2 := chart_scope a 0 (show 0<1 by decide)
    have J' : ∀ v,System v A.rows → (j:ℚ)<lin v (chart a 0) ∧
        lin v (chart a 0)<(j:ℚ)+1 := by
      intro v V
      exact J _ (child_rational_push a aP k rs S v V (active_implies_level a k base v V))
    obtain ⟨p,P⟩ := (proposeDirection_exact A (chart a 0) S C).mpr ⟨j,J'⟩
    exact ⟨p,by simpa [planeSliceProof,show completeProducer ⟨2,activeRows a k base⟩=none from R] using P⟩

theorem proposeSplit_shape (A : Numbered) (ts : List (Term ℕ)) (j : ℤ) (p : Proof)
    (H : proposeSplit A ts j=some p) : (proofShape p).leaves=2 ∧ (proofShape p).nodes=3 := by
  unfold proposeSplit at H
  split at H
  · cases E : completeProducer (leftSystem A ts j) with
    | none => simp [E] at H
    | some q =>
      cases F : completeProducer (rightSystem A ts j) with
      | none => simp [E,F] at H
      | some r =>
        have Q : p=Proof.split ts j q r := by simpa [E,F,eq_comm] using H
        obtain ⟨ql,rfl⟩ := producer_is_close _ _ E
        obtain ⟨rl,rfl⟩ := producer_is_close _ _ F
        subst p
        exact ⟨rfl,rfl⟩
  · contradiction

theorem firstSplit_shape (A : Numbered) (ts : List (Term ℕ)) (js : List ℤ) (p : Proof)
    (H : firstSplit A ts js=some p) : (proofShape p).leaves=2 ∧ (proofShape p).nodes=3 := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    cases K : proposeSplit A ts j with
    | none => exact ih (by simpa [firstSplit,K] using H)
    | some q =>
      have J : q=p := by simpa [firstSplit,K] using H
      exact J ▸ proposeSplit_shape A ts j q K

theorem planeSlice_shape (a : Fin 2→ℤ) (k : ℤ) (base : List Row) (p : Proof)
    (H : planeSliceProof a k base=some p) :
    (proofShape p).leaves≤2 ∧ (proofShape p).nodes≤3 := by
  unfold planeSliceProof at H
  dsimp only at H
  cases E : completeProducer ⟨2,activeRows a k base⟩ with
  | none =>
    have S : proposeDirection ⟨2,activeRows a k base⟩ (chart a 0)=some p := by simpa [E] using H
    obtain ⟨L,U⟩ := firstSplit_shape _ _ _ _ S
    exact ⟨L.le,U.le⟩
  | some q =>
    have J : q=p := by simpa [E] using H
    subst p
    obtain ⟨u,rfl⟩ := producer_is_close _ _ E
    simp [proofShape,Shape.leaves,Shape.nodes]

#print axioms planeSlice_complete
#print axioms planeSlice_shape
end BurningVerified.Symbolic.Refute.Transport
