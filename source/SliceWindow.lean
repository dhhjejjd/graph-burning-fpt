import OneSplit
set_option maxHeartbeats 2100000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def before {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) : Row := high (denseTerms a) (k-1)

theorem before_shift {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) :
    before a (k+1)=high (denseTerms a) k := by simp [before]

def activeRows {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) : List Row :=
  low (denseTerms a) k::before a k::base

theorem activeSigns {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) :
    EquationAt a k 0 1 (activeRows a k base) := by
  refine ⟨low (denseTerms a) k,before a k,rfl,rfl,⟨rfl,fun v=>rfl⟩,⟨?_,fun v=>rfl⟩⟩
  simp [before,high,negRow,denseRow]

theorem before_scope {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) :
    ∀ t∈(before a k).terms,t.1<n+1 := by
  intro t T
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
  exact dense_scope a u U

def windowChildren {n : ℕ} (a : Fin (n+1)→ℤ) : List Row→ℤ→ℕ→List Numbered
  | _,_,0 => []
  | base,k,len+1 =>
    childSystem a k (activeRows a k base)::windowChildren a (before a k::base) (k+1) len

def windowEnd {n : ℕ} (a : Fin (n+1)→ℤ) : List Row→ℤ→ℕ→List Row
  | base,k,0 => before a k::base
  | base,k,len+1 => windowEnd a (before a k::base) (k+1) len

def compileInside {n : ℕ} (a : Fin (n+1)→ℤ) (endProof : Proof) :
    List Row→ℤ→List Proof→Option Proof
  | base,k,[] =>
    if checkTree (n+1) (before a k::base) endProof then some endProof else none
  | base,k,p::ps => do
    let lo ← compileGuarded a k 0 1 (activeRows a k base) p
    let hi ← compileInside a endProof (before a k::base) (k+1) ps
    pure (.split (denseTerms a) k lo hi)

theorem compileInside_sound {n : ℕ} (a : Fin (n+1)→ℤ) (endProof : Proof)
    (base : List Row) (k : ℤ) (ps : List Proof) (q : Proof)
    (E : compileInside a endProof base k ps=some q) :
    checkTree (n+1) (before a k::base) q=true := by
  induction ps generalizing base k q with
  | nil =>
    unfold compileInside at E
    split at E
    · rename_i H
      cases E
      exact H
    · contradiction
  | cons p ps ih =>
    unfold compileInside at E
    cases L : compileGuarded a k 0 1 (activeRows a k base) p with
    | none => simp [L] at E
    | some l =>
      cases R : compileInside a endProof (before a k::base) (k+1) ps with
      | none => simp [L,R] at E
      | some r =>
        simp only [L,R] at E
        change some (.split (denseTerms a) k l r)=some q at E
        cases E
        have H := ih _ _ _ R
        rw [before_shift] at H
        have K := compileGuarded_sound a k 0 1 (activeRows a k base) p l L
        simp only [checkNumbered,Bool.and_eq_true] at K
        have J : (denseTerms a).all (fun t=>decide (t.1<n+1))=true :=
          List.all_eq_true.mpr (fun t T=>decide_eq_true (dense_scope a t T))
        simp only [checkTree,Bool.and_eq_true]
        exact ⟨⟨J,K.2⟩,H⟩

theorem compileInside_total {n : ℕ} (a : Fin (n+1)→ℤ) (A : divisor a=1)
    (endProof : Proof) (base : List Row) (k : ℤ) (ps : List Proof)
    (S : wellScoped (n+1) base)
    (E : checkTree (n+1) (windowEnd a base k ps.length) endProof=true)
    (W : List.Forall₂ (fun rows p => checkNumbered rows p=true)
      (windowChildren a base k ps.length) ps) :
    ∃ q,compileInside a endProof base k ps=some q := by
  induction ps generalizing base k with
  | nil =>
    have H : checkTree (n+1) (before a k::base) endProof=true := E
    exact ⟨endProof,by simp [compileInside,H]⟩
  | cons p ps ih =>
    obtain ⟨P,Q⟩ := List.forall₂_cons.mp W
    have N : wellScoped (n+1) (before a k::base) :=
      Fourier.addScopedRow S _ (before_scope a k)
    have X : wellScoped (n+1) (activeRows a k base) :=
      Fourier.addScopedRow N _ (dense_scope a)
    have G : guard a k 0 1 (activeRows a k base)=true := by
      have V : equationCheck a k 0 1 (activeRows a k base)=true := by
        have H : before a k=negRow (denseRow a k) := by
          unfold before high negRow denseRow
          congr 1
          change -(k-1+1)= -k
          omega
        change (equivalentAtWidth (n+1) (denseRow a k) (denseRow a k) &&
          equivalentAtWidth (n+1) (before a k) (negRow (denseRow a k)))=true
        simp [H,equivalentAtWidth]
      simp [guard,A,(scoped_exact _ _).mpr X,V]
    obtain ⟨l,L,_⟩ := compileGuarded_success a k 0 1 (activeRows a k base) p G P
    obtain ⟨r,R⟩ := ih (before a k::base) (k+1) N E Q
    exact ⟨.split (denseTerms a) k l r,by simp [compileInside,L,R]⟩

/-- Assemble all reduced refutations for the contiguous integer window
    [lo,lo+ps.length), between independently checked lower and upper tails. -/
def compileWindow {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (ps : List Proof) (below above : Proof) : Option Proof := do
  if checkTree (n+1) (low (denseTerms a) (lo-1)::base) below then
    let q ← compileInside a above base lo ps
    pure (.split (denseTerms a) (lo-1) below q)
  else none

theorem compileWindow_sound {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (ps : List Proof) (below above p : Proof) (S : wellScoped (n+1) base)
    (H : compileWindow a base lo ps below above=some p) :
    checkNumbered ⟨n+1,base⟩ p=true := by
  unfold compileWindow at H
  split at H
  · rename_i L
    cases R : compileInside a above base lo ps with
    | none => simp [R] at H
    | some q =>
      simp only [R] at H
      change some (.split (denseTerms a) (lo-1) below q)=some p at H
      cases H
      have Z := compileInside_sound a above base lo ps q R
      have D : (denseTerms a).all (fun t=>decide (t.1<n+1))=true :=
        List.all_eq_true.mpr (fun t T=>decide_eq_true (dense_scope a t T))
      simp only [checkNumbered,checkTree,Bool.and_eq_true]
      exact ⟨(scoped_exact _ _).mpr S,⟨D,L⟩,Z⟩
  · contradiction

theorem compileWindow_total {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (ps : List Proof) (below above : Proof) (S : wellScoped (n+1) base) (A : divisor a=1)
    (L : checkTree (n+1) (low (denseTerms a) (lo-1)::base) below=true)
    (E : checkTree (n+1) (windowEnd a base lo ps.length) above=true)
    (W : List.Forall₂ (fun rows p => checkNumbered rows p=true)
      (windowChildren a base lo ps.length) ps) :
    ∃ p,compileWindow a base lo ps below above=some p ∧ checkNumbered ⟨n+1,base⟩ p=true := by
  obtain ⟨q,Q⟩ := compileInside_total a A above base lo ps S E W
  let p := Proof.split (denseTerms a) (lo-1) below q
  have H : compileWindow a base lo ps below above=some p := by simp [compileWindow,L,Q,p]
  exact ⟨p,H,compileWindow_sound a base lo ps below above p S H⟩

#print axioms compileWindow_sound
#print axioms compileWindow_total
end BurningVerified.Symbolic.Refute.Transport
