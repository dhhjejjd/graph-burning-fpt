import PayloadSize
set_option maxHeartbeats 5100000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def baseCaps (D H : ℕ) : PayloadCaps := ⟨D,2^H,D+1,2^(farkasHeight D H),2^H⟩

def growCaps (D H : ℕ) (C : PayloadCaps) : PayloadCaps :=
  ⟨max D (C.terms*D),max (2^H) (C.coeff*2^(D*(H+1))),
    max (D+1) (C.uses+1),
    max (2^(farkasHeight D H)) (max C.mult (C.uses*(2^(D+H+D*(H+1))*C.mult))),
    max (2^H) C.level⟩

def LeafPayload (D H : ℕ) (us : List Use) : Prop :=
  (baseCaps D H).holds (.close us)

theorem growCaps_leaf (D H : ℕ) (C : PayloadCaps) {us : List Use} (R : LeafPayload D H us) :
    (growCaps D H C).holds (.close us) :=
  ⟨R.1.trans (le_max_left _ _),fun u U=>(R.2 u U).trans (le_max_left _ _)⟩

theorem growCaps_split {n : ℕ} (D H : ℕ) (C : PayloadCaps) (Z : n≤D)
    (a : Fin n→ℤ) (k : ℤ) (l r : Proof) (A : ∀ i,fitsHeight H (a i)) (K : fitsHeight H k)
    (L : (growCaps D H C).holds l) (R : (growCaps D H C).holds r) :
    (growCaps D H C).holds (.split (denseTerms a) k l r) := by
  refine ⟨?_,?_,K.trans (le_max_left _ _),L,R⟩
  · exact (by simpa [denseTerms] using Z : (denseTerms a).length≤D).trans (le_max_left _ _)
  · intro t T
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp T
    exact (A i).trans (le_max_left _ _)

theorem directLift_growCaps {n : ℕ} (D H : ℕ) (Z : n+1≤D) (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (P : matrixHeight ⟨n+1,base⟩ H) (A : ∀ i,fitsHeight H (a i))
    (K : fitsHeight H k) (C : PayloadCaps) (p q : Proof) (E : directSliceLift a k base p=some q)
    (F : C.holds p) : (growCaps D H C).holds q := by
  have L := directSliceLift_payload a k base H H A K le_rfl P p q E
    C.terms C.coeff C.uses C.mult C.level F
  have M : n*(H+1)≤D*(H+1) := Nat.mul_le_mul_right _ (by omega)
  have M' : n+1+H+n*(H+1)≤D+H+D*(H+1) := by omega
  have Q₁ := Nat.mul_le_mul_left C.coeff (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) M)
  have Q₂ := Nat.mul_le_mul_left C.uses
    (Nat.mul_le_mul_right C.mult (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) M'))
  exact purePayload_mono L
    ((Nat.mul_le_mul_left C.terms Z).trans (le_max_right _ _))
    (Q₁.trans (le_max_right _ _)) (le_max_right _ _)
    ((max_le_max le_rfl Q₂).trans (le_max_right _ _)) (le_max_right _ _)

theorem pureInsideN_payload {n : ℕ} (D H : ℕ) (Z : n+1≤D) (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (right : List Use) (ps : List Proof) (p : Proof)
    (C : PayloadCaps) (E : pureInsideN a right base lo ps=some p)
    (B : matrixHeight ⟨n+1,base⟩ H) (A : ∀ i,fitsHeight H (a i))
    (W : ∀ j<ps.length, fitsHeight H (lo+(j:ℤ)))
    (U : ∀ q∈ps,C.holds q) (R : LeafPayload D H right) :
    (growCaps D H C).holds p := by
  induction ps generalizing base lo p with
  | nil =>
    unfold pureInsideN at E
    dsimp only at E
    split at E
    · cases E
      exact growCaps_leaf D H C R
    · contradiction
  | cons p ps ih =>
    unfold pureInsideN at E
    obtain ⟨l,L,E⟩ := Option.bind_eq_some_iff.mp E
    obtain ⟨r,R',E⟩ := Option.bind_eq_some_iff.mp E
    cases E
    have H0 : fitsHeight H lo := by simpa using W 0 (by simp)
    have B' : matrixHeight ⟨n+1,before a lo::base⟩ H := by
      intro row R
      rcases List.mem_cons.mp R with rfl|S
      · exact before_height a lo H A H0
      · exact B row S
    have H1 (j : ℕ) (J : j<ps.length) : fitsHeight H (lo+1+(j:ℤ)) := by
      have T := W (j+1) (by simp;omega)
      rw [Nat.cast_add,Nat.cast_one] at T
      simpa only [add_assoc,add_comm (1:ℤ) (j:ℤ)] using T
    have U' (q : Proof) (Q : q∈ps) : C.holds q := U q (List.mem_cons_of_mem _ Q)
    exact growCaps_split D H C Z a lo l r A H0
      (directLift_growCaps D H Z a lo base B A H0 C p l L (U p (by simp)))
      (ih _ _ _ R' B' H1 U')

theorem pureWindowN_payload {n : ℕ} (D H : ℕ) (Z : n+1≤D) (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (left right : List Use) (ps : List Proof) (p : Proof)
    (C : PayloadCaps) (E : pureWindowN a base lo left right ps=some p)
    (B : matrixHeight ⟨n+1,base⟩ H) (A : ∀ i,fitsHeight H (a i))
    (W : ∀ j<ps.length, fitsHeight H (lo+(j:ℤ))) (K : fitsHeight H (lo-1))
    (U : ∀ q∈ps,C.holds q) (L : LeafPayload D H left) (R : LeafPayload D H right) :
    (growCaps D H C).holds p := by
  unfold pureWindowN at E
  split at E
  · obtain ⟨q,Q,E⟩ := Option.bind_eq_some_iff.mp E
    cases E
    exact growCaps_split D H C Z a (lo-1) (.close left) q A K (growCaps_leaf D H C L)
      (pureInsideN_payload D H Z a base lo right ps q C Q B A W U R)
  · contradiction

#print axioms pureWindowN_payload
end BurningVerified.Symbolic.Refute.Transport
