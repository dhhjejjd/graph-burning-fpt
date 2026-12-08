import ActiveChartHeight
open scoped BigOperators
set_option maxHeartbeats 5300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

section FiniteRows
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
variable (a : ι→V →ₗ[ℚ] ℚ) (b : ι→ℚ)

/-- When some row bounds forward travel, the minimum positive-slope ratio
    reaches a new active row, preserving all old active rows. -/
theorem firstActiveHit (x v : V) (F : ∀ i,a i x≤b i)
    (Z : ∀ i,a i x=b i → a i v=0) (P : ∃ i,0<a i v) :
    ∃ t : ℚ, 0<t ∧ (∀ i,a i (x+t•v)≤b i) ∧
      (∀ i,a i x=b i → a i (x+t•v)=b i) ∧
      ∃ j,a j x<b j ∧ a j (x+t•v)=b j ∧ 0<a j v := by
  classical
  let s := Finset.univ.filter (fun i=>0<a i v)
  let t (i : ι) := (b i-a i x)/(a i v)
  have S : s.Nonempty := by
    obtain ⟨i, H⟩ := P
    exact ⟨i,by simp [s,H]⟩
  obtain ⟨j,J,M⟩ := Finset.exists_min_image s t S
  have Vj : 0<a j v := (Finset.mem_filter.mp J).2
  have Xj : a j x<b j := lt_of_le_of_ne (F j) (by
    intro A
    rw [Z j A] at Vj
    exact (lt_irrefl 0) Vj)
  have X : 0<t j := div_pos (sub_pos.mpr Xj) Vj
  have Eq (i : ι) : a i (x+t j•v)=a i x+(t j)*(a i v) := by
    simp
  refine ⟨t j,X,?_,?_,j,Xj,?_,Vj⟩
  · intro i
    rw [Eq]
    by_cases Hi : 0<a i v
    · have H := M i (by simp [s,Hi])
      have R := (le_div_iff₀ Hi).mp H
      linarith only [R]
    · have R := mul_nonpos_of_nonneg_of_nonpos X.le (not_lt.mp Hi)
      linarith only [R,F i]
  · intro i I
    simp [Eq,Z i I,I]
  · rw [Eq]
    have E : (t j)*(a j v)=b j-a j x := div_mul_cancel₀ _ Vj.ne'
    linarith only [E]

end FiniteRows

def rationalRow {d : ℕ} (r : Row) : QVec d →ₗ[ℚ] ℚ where
  toFun v := ∑ i,(coeffOf d r.terms i:ℚ)*v i
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rationalRow_eq_lin {d : ℕ} (r : Row) (W : ∀ t∈r.terms,t.1<d) (x : QVec d) :
    rationalRow r x=lin (extendRat x) r.terms := by
  rw [sparse_lin _ W]
  simp [rationalRow,qform,extendRat_fin]

theorem bounded_has_forward {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (x v : QVec d) (F : System (extendRat x) base)
    (V : v≠0) : ∃ i : Fin base.length,0<rationalRow (base.get i) v := by
  classical
  by_contra E
  push Not at E
  have Ray (t : ℚ) (T : 0≤t) : System (extendRat (x+t•v)) base := by
    intro r R
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp R
    have A := F _ (List.get_mem _ i)
    change lin (extendRat x) (base.get i).terms ≤ _ at A
    change lin (extendRat (x+t•v)) (base.get i).terms ≤ _
    rw [← rationalRow_eq_lin _ (W _ (List.get_mem _ i))] at A ⊢
    simp only [map_add,map_smul,smul_eq_mul]
    have Q := mul_nonpos_of_nonneg_of_nonpos T (E i)
    linarith only [A,Q]
  have N : ∃ i,v i≠0 := by
    by_contra C
    push Not at C
    exact V (funext C)
  obtain ⟨i,N⟩ := N
  obtain ⟨b,Bp,Bd⟩ := B
  let t := (b+|x i|+1)/|v i|
  have T : 0≤t := div_nonneg (by positivity) (abs_nonneg _)
  have H := Bd _ (Ray t T) i i.isLt
  rw [extendRat_fin] at H
  have K : |t*v i|≤|x i+t*v i|+|x i| := by
    have A := abs_sub (x i+t*v i) (x i)
    rw [add_sub_cancel_left] at A
    exact A
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at H
  rw [abs_mul,abs_of_nonneg T] at K
  have L : t*|v i|=b+|x i|+1 := div_mul_cancel₀ _ (abs_ne_zero.mpr N)
  linarith only [H,K,L]

theorem bounded_active_step {d : ℕ} {base : List Row} (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (x v : QVec d) (F : System (extendRat x) base)
    (V : v≠0) (Z : ∀ i : Fin base.length,
      rationalRow (base.get i) x=(base.get i).rhs → rationalRow (base.get i) v=0) :
    ∃ y : QVec d, System (extendRat y) base ∧
      (∀ i : Fin base.length,rationalRow (base.get i) x=(base.get i).rhs →
        rationalRow (base.get i) y=(base.get i).rhs) ∧
      ∃ j : Fin base.length,rationalRow (base.get j) x<(base.get j).rhs ∧
        rationalRow (base.get j) y=(base.get j).rhs := by
  have Q (i : Fin base.length) : rationalRow (base.get i) x≤(base.get i).rhs := by
    rw [rationalRow_eq_lin _ (W _ (List.get_mem _ i))]
    exact F _ (List.get_mem _ i)
  obtain ⟨t,_,Y,K,j,L,R,_⟩ := firstActiveHit (fun i=>rationalRow (base.get i))
    (fun i=>(base.get i).rhs) x v Q Z (bounded_has_forward W B x v F V)
  refine ⟨x+t•v,?_,K,j,L,R⟩
  intro r R
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp R
  change lin (extendRat (x+t•v)) (base.get i).terms ≤ _
  rw [← rationalRow_eq_lin _ (W _ (List.get_mem _ i))]
  exact Y i

#print axioms bounded_active_step
end BurningVerified.Symbolic.Refute.Transport
