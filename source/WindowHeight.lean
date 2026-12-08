import RowHeight
set_option maxHeartbeats 4300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem fitsHeight_mono {h k : ℕ} {z : ℤ} (A : h≤k) (H : fitsHeight h z) : fitsHeight k z :=
  H.trans (Nat.pow_le_pow_right (by decide) A)

theorem rowHeight_mono {n h k : ℕ} {r : Row} (A : h≤k) (H : rowHeight n h r) : rowHeight n k r :=
  ⟨fitsHeight_mono A H.1,fun i=>fitsHeight_mono A (H.2 i)⟩

theorem low_height {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (H : ℕ)
    (G : ∀ i,fitsHeight H (a i)) (K : fitsHeight H k) :
    rowHeight (n+1) H (low (denseTerms a) k) := by
  refine ⟨K,?_⟩
  intro i
  change fitsHeight H (coeffOf (n+1) (denseTerms a) i)
  rw [coeff_dense]
  exact G i

theorem before_height {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (H : ℕ)
    (G : ∀ i,fitsHeight H (a i)) (K : fitsHeight H k) :
    rowHeight (n+1) H (before a k) := by
  have E : before a k=denseRow (-a) (-k) := by
    unfold before high denseRow denseTerms
    simp [scale,List.map_ofFn,Pi.neg_apply]; rfl
  rw [E]
  refine ⟨?_,?_⟩
  · change fitsHeight H (-k)
    simpa only [fitsHeight,Int.natAbs_neg] using K
  · intro i
    change fitsHeight H (coeffOf (n+1) (denseTerms (-a)) i)
    rw [coeff_dense]
    simpa only [Pi.neg_apply,fitsHeight,Int.natAbs_neg] using G i

theorem windowChildren_height {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ) (sz H A K : ℕ)
    (U : ∀ i,fitsHeight A (a i)) (V : ∀ r∈base,rowHeight (n+1) H r)
    (W : ∀ j<sz,fitsHeight K (lo+(j:ℤ))) (AH : A≤H) (KH : K≤H) :
    ∀ M∈windowChildren a base lo sz, ∀ r∈M.rows,rowHeight n (sliceHeight n H A K) r := by
  induction sz generalizing lo base with
  | zero => simp [windowChildren]
  | succ sz ih =>
    have W0 : fitsHeight K lo := by simpa using W 0 (by omega)
    have V0 := before_height a lo H (fun i=>fitsHeight_mono AH (U i)) (fitsHeight_mono KH W0)
    intro M D
    rcases List.mem_cons.mp D with rfl|D
    · intro r R
      change r∈(activeRows a lo base).map (childRow a lo) at R
      obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
      apply childRow_height a lo s A H K U _ W0
      rcases List.mem_cons.mp S with rfl|S
      · exact low_height a lo H (fun i=>fitsHeight_mono AH (U i)) (fitsHeight_mono KH W0)
      rcases List.mem_cons.mp S with rfl|S
      · exact V0
      · exact V s S
    · refine ih (before a lo::base) (lo+1) ?_ ?_ M D
      · intro r R
        rcases List.mem_cons.mp R with rfl|R
        · exact V0
        · exact V r R
      · intro j J
        have C := W (j+1) (by omega)
        rw [Nat.cast_add,Nat.cast_one] at C
        have E : lo+1+(j:ℤ)=lo+((j:ℤ)+1) := by omega
        rwa [E]

def amplifiedHeight (c n h : ℕ) := (c+5)*(n+2)*(h+1)

theorem sliceHeight_amplification (c n h a k : ℕ)
    (A : a≤c*(h+1)) (K : k≤c*(h+1)) :
    sliceHeight n h a k+1≤amplifiedHeight c n h := by
  unfold sliceHeight amplifiedHeight
  have H := Nat.mul_le_mul_left n (Nat.add_le_add_right A 1)
  have H1 : 1≤h+1 := by omega
  have B := Nat.mul_le_mul_left n H1
  nlinarith only [H,K,B]

/-- Exact algebraic cost of repeated substitution, after direction and
    level heights are bounded in each parent. It is linear in input
    height at every fixed depth, not a repeated exponent on that input. -/
def chainHeight (c D h : ℕ) : ℕ→ℕ
  | 0=>h+1
  | t+1=>(c+5)*(D+2)*chainHeight c D h t

theorem chainHeight_exact (c D h t : ℕ) :
    chainHeight c D h t=((c+5)*(D+2))^t*(h+1) := by
  induction t with
  | zero => simp [chainHeight]
  | succ t ih => rw [chainHeight,ih,Nat.pow_succ']; ring

#print axioms windowChildren_height
#print axioms sliceHeight_amplification
#print axioms chainHeight_exact
end BurningVerified.Symbolic.Refute.Transport
