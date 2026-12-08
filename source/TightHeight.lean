import TightOriginal
import TightExists
import ReadyBudget
open scoped BigOperators
set_option maxHeartbeats 5700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

def OriginalTight {n : ℕ} (base : List Row) (D : TightUse n) : Prop :=
  ∃ r∈base,D.raw=coeffOf (n+1) r.terms ∧ D.value=(r.rhs:ℚ)/(divisor D.raw:ℚ) ∧
    ∃ i,D.raw i≠0

theorem tight_original_exists {n : ℕ} {base : List Row} (W : wellScoped (n+1) base)
    (B : BoundedRelaxation ⟨n+1,base⟩) (O : ∃ o : QVec (n+1),System (extendRat o) base)
    (N : ¬SpansFull (d:=n+1) base) :
    ∃ D : TightUse n,OriginalTight base D ∧ ∃ P,tightPlan base D=some P := by
  obtain ⟨r,R,Ne,E⟩ := nofull_has_original_tight W B O N
  let a := coeffOf (n+1) r.terms
  let b := primitiveNormal a
  let val : ℚ := (r.rhs:ℚ)/(divisor a:ℚ)
  have J : (divisor a:ℚ)≠0 := by exact_mod_cast (divisor_pos_of_nonzero a Ne).ne'
  have Eq (x : QVec (n+1)) (X : System (extendRat x) base) : qdotN (castNormal b) x=val := by
    apply (eq_div_iff J).mpr
    rw [mul_comm,← primitiveNormal_scale_rat a x]
    exact E x X
  obtain ⟨p,P⟩ := rationalBoundUse_exists base (castNormal b) val W O (fun x X=>(Eq x X).le)
  obtain ⟨q,Q⟩ := rationalBoundUse_exists base (-castNormal b) (-val) W O
    (fun x X=>by rw [qdotN_neg_left,Eq x X])
  let D : TightUse n := ⟨a,val,p,q⟩
  have T := primitiveNormal_primitive a Ne
  dsimp [b] at P Q
  exact ⟨D,⟨r,R,rfl,rfl,Ne⟩,
    ⟨⟨b,ceilR val,windowCount (ceilR val) val.floor⟩,by simp [tightPlan,D,b,T,P,Q]⟩⟩

theorem original_tight_height {n h : ℕ} (base : List Row) (D : TightUse n) (P : SplitPlan n)
    (B : matrixHeight ⟨n+1,base⟩ h) (O : OriginalTight base D)
    (H : tightPlan base D=some P) :
    (∀ i,fitsHeight h (P.dir i)) ∧
    (∀ j<P.levels,fitsHeight (h+1) (P.lo+(j:ℤ))) ∧ fitsHeight (h+1) (P.lo-1) := by
  obtain ⟨r,R,Raw,Val,Ne⟩ := O
  have G : 1≤(divisor D.raw:ℚ) := by exact_mod_cast divisor_pos_of_nonzero D.raw Ne
  have V : |D.value|≤((2^h:ℕ):ℚ) := by
    have A : |(r.rhs:ℚ)|≤((2^h:ℕ):ℚ) := by
      rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact_mod_cast (B r R).1
    have Pos : (0:ℚ)<(divisor D.raw:ℚ) := lt_of_lt_of_le zero_lt_one G
    rw [Val,div_eq_mul_inv,abs_mul,abs_of_nonneg (inv_nonneg.mpr Pos.le),← div_eq_mul_inv]
    apply (div_le_iff₀ Pos).mpr
    exact A.trans (le_mul_of_one_le_right (by positivity) G)
  obtain ⟨Tail,_⟩ := rationalBound_to_tail_height D.value D.value h V V
  unfold tightPlan at H
  dsimp only at H
  split at H
  · cases H
    refine ⟨?_,?_,Tail⟩
    · intro i
      have B' : fitsHeight h (D.raw i) := Raw.symm ▸ (B r R).2 i
      apply abs_cast_bound
      have W : |(D.raw i:ℚ)|≤((2^h:ℕ):ℚ) := by
        rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
        exact_mod_cast B'
      have E : (D.raw i:ℚ)=(divisor D.raw:ℚ)*(primitiveNormal D.raw i:ℚ) := by
        have Z := Int.ediv_mul_cancel (divisor_dvd_coeff D.raw i)
        exact_mod_cast (by rw [mul_comm]; exact Z.symm)
      have Y : |(primitiveNormal D.raw i:ℚ)|≤|(D.raw i:ℚ)| := by
        rw [E,abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤(divisor D.raw:ℚ))]
        exact le_mul_of_one_le_left (abs_nonneg _) G
      exact Y.trans W
    · intro j J
      let l := ceilR D.value
      let k := l+(j:ℤ)
      have G' : l≤k := by dsimp [k];omega
      have K' : k≤D.value.floor := by
        change j<windowCount l D.value.floor at J
        unfold windowCount at J
        dsimp [k]
        omega
      have A := (ceilR_le_iff _ _).mp G'
      have B' := (le_floorR_iff _ _).mp K'
      have E : (k:ℚ)=D.value := le_antisymm B' A
      exact fitsHeight_mono (by omega) (abs_cast_bound (E.symm ▸ V))
  · contradiction

#print axioms tight_original_exists
#print axioms original_tight_height
end BurningVerified.Symbolic.Refute.Transport
