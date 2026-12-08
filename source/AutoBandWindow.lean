import IntegerBand
import WindowPropose
set_option maxHeartbeats 2300000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier

def windowCount (lo hi : ℤ) : ℕ := (hi-lo+1).toNat

theorem windowCount_end (lo hi : ℤ) (H : lo-1≤hi) :
    lo+(windowCount lo hi:ℤ)=hi+1 := by
  have E := Int.toNat_of_nonneg (a:=hi-lo+1) (by omega)
  change ((windowCount lo hi:ℕ):ℤ)=_ at E
  omega

theorem end_scope {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (m : ℕ)
    (W : wellScoped (n+1) base) : wellScoped (n+1) (windowEnd a base lo m) := by
  induction m generalizing base lo with
  | zero => exact addScopedRow W _ (before_scope a lo)
  | succ m ih => exact ih _ _ (addScopedRow W _ (before_scope a lo))

theorem end_mem {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (m : ℕ)
    (r : Row) (R : r∈base) : r∈windowEnd a base lo m := by
  induction m generalizing base lo with
  | zero => exact List.mem_cons_of_mem _ R
  | succ m ih => exact ih _ _ (List.mem_cons_of_mem _ R)

theorem end_head {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (m : ℕ) :
    before a (lo+(m:ℤ))∈windowEnd a base lo m := by
  induction m generalizing base lo with
  | zero => simp [windowEnd]
  | succ m ih =>
    have E : lo+((m+1:ℕ):ℤ)=lo+1+(m:ℤ) := by omega
    rw [E]
    exact ih _ _

theorem before_rat {n : ℕ} (a : Fin (n+1)→ℤ) (lo : ℤ) (v : ℕ→ℚ) :
    Holds v (before a lo) ↔ (lo:ℚ)≤lin v (denseTerms a) := by
  have E : lo-1+1=lo := by omega
  simp [before, high, Holds, E,lin_scale, neg_le_neg_iff]

theorem band_tails {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo hi : ℤ)
    (W : wellScoped (n+1) base) (J : lo-1≤hi)
    (E : (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi)) :
    ¬RationalFeasible (low (denseTerms a) (lo-1)::base) ∧
      ¬RationalFeasible (windowEnd a base lo (windowCount lo hi)) := by
  have T (v : ℕ→ℚ) (V : System v base) :
      (lo:ℚ)-1<lin v (denseTerms a) ∧ lin v (denseTerms a)<(hi:ℚ)+1 :=
    (directionBand _ _).finiteLevels_tails lo hi E
      ((directionBand_exact ⟨n+1,base⟩ (denseTerms a) W (dense_scope a) _).mpr ⟨v,V,rfl⟩)
  constructor
  · rintro ⟨v,V⟩
    have B : System v base := fun r R=>V r (List.mem_cons_of_mem _ R)
    have L := V (low (denseTerms a) (lo-1)) (by simp)
    change lin v (denseTerms a)≤((lo-1:ℤ):ℚ) at L
    rw [Int.cast_sub,Int.cast_one] at L
    exact not_lt_of_ge L (T v B).1
  · rintro ⟨v,V⟩
    have B : System v base := fun r R=>V r (end_mem a base lo _ r R)
    have Z := V _ (end_head a base lo (windowCount lo hi))
    rw [windowCount_end lo hi J,before_rat,Int.cast_add,Int.cast_one] at Z
    exact not_lt_of_ge Z (T v B).2

/-- The child callback is untrusted. All returned certificates are checked
    again when lifted; a missing/malformed answer never establishes infeasibility. -/
def windowWith {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (size : ℕ) : Option Proof := do
  let p ← completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩
  let q ← completeProducer ⟨n+1,windowEnd a base lo size⟩
  let ps ← (windowChildren a base lo size).mapM solve
  compileWindow a base lo ps p q

theorem windowWith_sound {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (size : ℕ) (p : Proof)
    (W : wellScoped (n+1) base) (H : windowWith solve a base lo size=some p) :
    checkNumbered ⟨n+1,base⟩ p=true := by
  unfold windowWith at H
  cases L : completeProducer ⟨n+1,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at H
  | some l =>
    cases U : completeProducer ⟨n+1,windowEnd a base lo size⟩ with
    | none => simp [L,U] at H
    | some u =>
      cases T : (windowChildren a base lo size).mapM solve with
      | none => simp [L,U,T] at H
      | some ps =>
        exact compileWindow_sound a base lo ps l u p W (by simpa [L,U,T] using H)

theorem checked_mapM (solve : Numbered→Option Proof) (cs : List Numbered)
    (S : ∀ c∈cs,∃ p,solve c=some p ∧ checkNumbered c p=true) :
    ∃ ps,cs.mapM solve=some ps ∧ ps.length=cs.length ∧
      List.Forall₂ (fun c p=>checkNumbered c p=true) cs ps := by
  induction cs with
  | nil => exact ⟨[],rfl,rfl,.nil⟩
  | cons c cs ih =>
    obtain ⟨p,P,C⟩ := S c (by simp)
    obtain ⟨ps,E,J,F⟩ := ih (fun d D=>S d (List.mem_cons_of_mem _ D))
    exact ⟨p::ps,by simp [List.mapM_cons,P,E],by simp [J],.cons C F⟩

theorem children_length {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (size : ℕ) : (windowChildren a base lo size).length=size := by
  induction size generalizing base lo with
  | zero => rfl
  | succ size ih => simp [windowChildren,ih]

theorem windowWith_total {n : ℕ} (solve : Numbered→Option Proof) (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (size : ℕ)
    (W : wellScoped (n+1) base) (A : divisor a=1)
    (L : ¬RationalFeasible (low (denseTerms a) (lo-1)::base))
    (U : ¬RationalFeasible (windowEnd a base lo size))
    (S : ∀ c∈windowChildren a base lo size,∃ p,solve c=some p ∧ checkNumbered c p=true) :
    ∃ p,windowWith solve a base lo size=some p ∧ checkNumbered ⟨n+1,base⟩ p=true := by
  let AL : Numbered := ⟨n+1,low (denseTerms a) (lo-1)::base⟩
  let AU : Numbered := ⟨n+1,windowEnd a base lo size⟩
  have SL : wellScoped AL.width AL.rows := addScopedRow W _ (dense_scope a)
  have SU : wellScoped AU.width AU.rows := end_scope a base lo size W
  obtain ⟨l,R⟩ := (completeProducer_exact AL SL).mpr L
  obtain ⟨u,T⟩ := (completeProducer_exact AU SU).mpr U
  have X := completeProducer_sound AL SL l R
  have Y := completeProducer_sound AU SU u T
  obtain ⟨ps,K,D,F⟩ := checked_mapM solve _ S
  rw [children_length] at D
  change checkNumbered ⟨n+1,low (denseTerms a) (lo-1)::base⟩ l=true at X
  change checkNumbered ⟨n+1,windowEnd a base lo size⟩ u=true at Y
  simp only [checkNumbered,Bool.and_eq_true] at X Y
  rw [← D] at Y F
  obtain ⟨p,P,Q⟩ := compileWindow_total a base lo ps l u W A X.2 Y.2 F
  dsimp [AL] at R
  dsimp [AU] at T
  exact ⟨p,by simp [windowWith,R,T,K,P],Q⟩

#print axioms band_tails
#print axioms windowWith_total
end BurningVerified.Symbolic.Refute.Transport
