import SelectedHeight
set_option maxHeartbeats 5800000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem reconstruct_cast_length (A : Numbered) {a b : ℕ} (h : a=b) (idx : Fin b→ℕ) :
    reconstructSupport A (fun i : Fin a=>idx (Fin.cast h i))=reconstructSupport A idx := by
  subst b
  rfl

def GoodSupport (h : ℕ) (A : Numbered) (idx : List ℕ) : Prop :=
  ∃ us,reconstructSupport A (fun i : Fin idx.length=>idx.get i)=some us ∧
    ∀ u∈us,u.2≤2^(farkasHeight A.width h)

noncomputable def selectedSupport (h : ℕ) (A : Numbered) : Option (List ℕ) := by
  classical
  exact if H : ∃ idx,GoodSupport h A idx then some (Classical.choose H) else none

theorem goodSupport_exists (h : ℕ) (A : Numbered) (S : wellScoped A.width A.rows)
    (B : matrixHeight A h) (N : ¬RationalFeasible A.rows) : ∃ idx, GoodSupport h A idx := by
  obtain ⟨s,idx,us,R,U⟩ := reconstructSupport_exists A h S B N
  have E : (fun i : Fin (List.ofFn idx).length=>(List.ofFn idx).get i)=
    (fun i=>idx (Fin.cast List.length_ofFn i)) := funext (List.get_ofFn idx)
  exact ⟨List.ofFn idx,us,by rw [E,reconstruct_cast_length];exact R,U⟩

theorem selectedSmallLeaf_ready (h : ℕ) (A : Numbered) (S : wellScoped A.width A.rows)
    (B : matrixHeight A h) (N : ¬RationalFeasible A.rows) :
    ∃ us,smallSupportOracle h (selectedSupport h) A=some us ∧ checkNumbered A (.close us)=true := by
  classical
  have E := goodSupport_exists h A S B N
  obtain ⟨us,Q,U⟩ := Classical.choose_spec E
  refine ⟨us,?_,(reconstructSupport_sound A _ us Q).1⟩
  unfold smallSupportOracle
  have J : selectedSupport h A=some (Classical.choose E) := by simp [selectedSupport,E]
  rw [J]
  dsimp only [Bind.bind,Option.bind]
  rw [Q]
  dsimp only [Bind.bind,Option.bind]
  rw [if_pos (List.all_eq_true.mpr (fun u U'=>decide_eq_true (U u U')))]

theorem fitsHeight_add_one {h : ℕ} {z : ℤ} (B : fitsHeight h z) : fitsHeight (h+1) (z+1) := by
  have H := Int.natAbs_add_le z 1
  unfold fitsHeight at B ⊢
  rw [Nat.pow_succ]
  have P : (1:ℕ)≤2^h := one_le_pow₀ (by decide)
  change (z+1).natAbs≤z.natAbs+1 at H
  omega

theorem windowEnd_uniform_height {n : ℕ} (a : Fin (n+1)→ℤ)
    (base : List Row) (lo : ℤ) (size H : ℕ)
    (A : ∀ i,fitsHeight H (a i)) (B : matrixHeight ⟨n+1,base⟩ H)
    (K : ∀ j≤size,fitsHeight H (lo+(j:ℤ))) :
    matrixHeight ⟨n+1,windowEnd a base lo size⟩ H := by
  induction size generalizing base lo with
  | zero =>
    intro r R
    rcases List.mem_cons.mp R with rfl|R
    · exact before_height a lo H A (by simpa using K 0 le_rfl)
    · exact B r R
  | succ size ih =>
    apply ih _ _ ?_ ?_
    · intro r R
      rcases List.mem_cons.mp R with rfl|R
      · exact before_height _ _ _ A (by simpa using K 0 (Nat.zero_le _))
      · exact B r R
    · intro j J
      have X := K (j+1) (by omega)
      have E : lo+1+(j:ℤ)=lo+((j+1:ℕ):ℤ) := by push_cast; ring
      rw [E]
      exact X

theorem windowEnd_plus_height {n : ℕ} (P : SplitPlan n) (base : List Row) (H : ℕ)
    (B : matrixHeight ⟨n+1,base⟩ H) (A : ∀ i,fitsHeight H (P.dir i))
    (K : ∀ j<P.levels,fitsHeight H (P.lo+(j:ℤ))) (L : fitsHeight H (P.lo-1)) :
    matrixHeight ⟨n+1,windowEnd P.dir base P.lo P.levels⟩ (H+1) := by
  apply windowEnd_uniform_height _ _ _ _ _
    (fun i=>fitsHeight_mono (Nat.le_succ _) (A i)) (matrixHeight_mono (Nat.le_succ _) B)
  intro j J
  by_cases T : j<P.levels
  · exact fitsHeight_mono (Nat.le_succ _) (K j T)
  · cases j with
    | zero =>
      have E := fitsHeight_add_one L
      have Q : P.lo-1+1=P.lo+(0:ℕ) := by omega
      rw [Q] at E
      exact E
    | succ j =>
      have E := fitsHeight_add_one (K j (by omega))
      have Q : P.lo+(j:ℤ)+1 = P.lo+((j+1:ℕ):ℤ) := by push_cast; ring
      rw [Q] at E
      exact E

#print axioms selectedSmallLeaf_ready
#print axioms windowEnd_plus_height
end BurningVerified.Symbolic.Refute.Transport
