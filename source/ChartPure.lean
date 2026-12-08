import AuxBounded
set_option maxHeartbeats 4200000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

/-- Tail certificates are supplied by an untrusted rational oracle. Both
    tails are replayed as original-row Farkas leaves. -/
def pureInsideN {n : ℕ} (a : Fin (n+1)→ℤ) (right : List Use) :
    List Row→ℤ→List Proof→Option Proof
  | base,k,[] =>
    let p := Proof.close right
    if checkNumbered ⟨n+1,before a k::base⟩ p then some p else none
  | base,k,p::ps => do
    let l ← directSliceLift a k base p
    let r ← pureInsideN a right (before a k::base) (k+1) ps
    pure (.split (denseTerms a) k l r)

def pureWindowN {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (left right : List Use) (ps : List Proof) : Option Proof :=
  if scopeCheck (n+1) base && decide (divisor a=1) &&
      checkNumbered ⟨n+1,low (denseTerms a) (lo-1)::base⟩ (.close left) then do
    let q ← pureInsideN a right base lo ps
    pure (.split (denseTerms a) (lo-1) (.close left) q)
  else none

theorem pureInsideN_checked {n : ℕ} (a : Fin (n+1)→ℤ) (right : List Use)
    (base : List Row) (lo : ℤ) (ps : List Proof) (p : Proof) (W : wellScoped (n+1) base)
    (H : pureInsideN a right base lo ps=some p) :
    checkNumbered ⟨n+1,before a lo::base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves=leafSum ps+1 ∧
      (proofShape p).nodes=nodeSum ps+ps.length+1 := by
  induction ps generalizing base lo p with
  | nil =>
    unfold pureInsideN at H
    dsimp only at H
    split at H
    · rename_i J
      cases H
      exact ⟨J,rfl,rfl,rfl⟩
    · contradiction
  | cons c cs ih =>
    unfold pureInsideN at H
    cases L : directSliceLift a lo base c with
    | none => simp [L] at H
    | some l =>
      cases R : pureInsideN a right (before a lo::base) (lo+1) cs with
      | none => simp [L,R] at H
      | some r =>
        have P : Proof.split (denseTerms a) lo l r=p := by simpa [L,R] using H
        subst p
        have S : wellScoped (n+1) (before a lo::base) :=
          addScopedRow W _ (before_scope a lo)
        obtain ⟨A,B,C,_,_⟩ := directSliceLift_checked a lo base c l L
        obtain ⟨D,E,F,G⟩ := ih _ _ _ S R
        rw [before_shift] at D
        refine ⟨checked_split a _ lo S l r A D,by simp [purePlanarTree,B,E],?_,?_⟩
        · simp only [proofShape,Shape.leaves,C,F,leafSum,List.map_cons,List.sum_cons]
          omega
        · simp only [proofShape,Shape.nodes,C,G,nodeSum,List.map_cons,List.sum_cons,List.length_cons]
          omega

theorem pureWindowN_checked {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (left right : List Use) (ps : List Proof) (p : Proof)
    (H : pureWindowN a base lo left right ps=some p) :
    checkNumbered ⟨n+1,base⟩ p=true ∧ purePlanarTree p=true ∧
      (proofShape p).leaves=leafSum ps+2 ∧
      (proofShape p).nodes=nodeSum ps+ps.length+3 := by
  unfold pureWindowN at H
  split at H
  · rename_i J
    simp only [Bool.and_eq_true] at J
    have W := (scoped_exact _ _).mp J.1.1
    cases R : pureInsideN a right base lo ps with
    | none => simp [R] at H
    | some r =>
      have P : Proof.split (denseTerms a) (lo-1) (.close left) r=p := by simpa [R] using H
      subst p
      obtain ⟨A,B,C,D⟩ := pureInsideN_checked a right base lo ps r W R
      refine ⟨checked_split a base _ W (.close left) r J.2 A,by simp [purePlanarTree,B],?_,?_⟩
      · simp only [proofShape,Shape.leaves,C]; omega
      · simp only [proofShape,Shape.nodes,D]; omega
  · contradiction

theorem pureInsideN_total {n : ℕ} (a : Fin (n+1)→ℤ) (right : List Use) (base : List Row)
    (lo : ℤ) (ps : List Proof) (W : wellScoped (n+1) base) (A : divisor a=1)
    (R : checkNumbered ⟨n+1,windowEnd a base lo ps.length⟩ (.close right)=true)
    (C : List.Forall₂ (fun M p=>checkNumbered M p=true ∧ purePlanarTree p=true)
      (windowChildren a base lo ps.length) ps) :
    ∃ p,pureInsideN a right base lo ps=some p := by
  induction ps generalizing base lo with
  | nil =>
    have K : checkNumbered ⟨n+1,before a lo::base⟩ (.close right)=true := R
    exact ⟨.close right,by simp [pureInsideN,K]⟩
  | cons c cs ih =>
    obtain ⟨F,G⟩ := List.forall₂_cons.mp C
    obtain ⟨l,L⟩ := directSliceLift_total a A lo base W c F.2 F.1
    have W' := addScopedRow W _ (before_scope a lo)
    obtain ⟨r,T⟩ := ih (before a lo::base) (lo+1) W' R G
    exact ⟨.split (denseTerms a) lo l r,by simp [pureInsideN,L,T]⟩

theorem pureWindowN_total {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (left right : List Use) (ps : List Proof) (W : wellScoped (n+1) base) (A : divisor a=1)
    (L : checkNumbered ⟨n+1,low (denseTerms a) (lo-1)::base⟩ (.close left)=true)
    (R : checkNumbered ⟨n+1,windowEnd a base lo ps.length⟩ (.close right)=true)
    (C : List.Forall₂ (fun M p=>checkNumbered M p=true ∧ purePlanarTree p=true)
      (windowChildren a base lo ps.length) ps) :
    ∃ p,pureWindowN a base lo left right ps=some p := by
  obtain ⟨p,P⟩ := pureInsideN_total a right base lo ps W A R C
  exact ⟨.split (denseTerms a) (lo-1) (.close left) p,by simp [pureWindowN,(scoped_exact _ _).mpr W,A,L,P]⟩

#print axioms pureWindowN_checked
#print axioms pureWindowN_total
end BurningVerified.Symbolic.Refute.Transport
