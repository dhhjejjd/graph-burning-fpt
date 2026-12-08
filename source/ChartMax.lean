import ActiveHull
open scoped BigOperators
set_option maxHeartbeats 5600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def chosenCramer {d : ℕ} (base : List Row) (f : Fin d→Fin base.length) : QVec d :=
  let M := activeMat f
  let b : Fin d→ℤ := fun i=>(base.get (f i)).rhs
  fun j=>((M.updateCol j b).det:ℚ)/(M.det:ℚ)

theorem active_finite {d : ℕ} (base : List Row) (W : wellScoped d base) :
    {x : QVec d | System (extendRat x) base ∧ ActivePoint base x}.Finite := by
  apply (Set.finite_range (chosenCramer (d:=d) base)).subset
  rintro x ⟨_,f,N,A⟩
  refine ⟨f,?_⟩
  funext j
  symm
  apply cramer_ratio _ _ _ N _ j
  intro i
  have E := (A i).2
  rw [sparse_lin _ (W _ (List.get_mem _ _))] at E
  simpa only [qform,extendRat_fin,activeMat] using E

def anchoredMatrix {d : ℕ} (o : QVec d) (p : Fin d→QVec d) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j=>p j i-o i

theorem anchored_update {d : ℕ} (o : QVec d) (p : Fin d→QVec d) (j : Fin d) (x : QVec d) :
    anchoredMatrix o (Function.update p j x)=(anchoredMatrix o p).updateCol j (x-o) := by
  ext i k
  by_cases H : k=j
  · subst k
    simp [anchoredMatrix,Matrix.updateCol_self]
  · simp [anchoredMatrix,Function.update_of_ne H,Matrix.updateCol_ne H]

theorem anchoredMix_det_le {d : ℕ} (o : QVec d) (p : Fin d→QVec d) (j : Fin d)
    (x y : QVec d) (u v M : ℚ) (U : 0≤u) (V : 0≤v) (S : u+v=1)
    (X : |(anchoredMatrix o (Function.update p j x)).det|≤M)
    (Y : |(anchoredMatrix o (Function.update p j y)).det|≤M) :
    |(anchoredMatrix o (Function.update p j (u•x+v•y))).det|≤M := by
  rw [anchored_update] at X Y ⊢
  have E : u•x+v•y-o=u•(x-o)+v•(y-o) := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have Z := congrArg (fun a : ℚ=>a*o i) S
    nlinarith only [Z]
  rw [E,Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg U,abs_of_nonneg V]
  exact (add_le_add (mul_le_mul_of_nonneg_left X U) (mul_le_mul_of_nonneg_left Y V)).trans_eq
    (by rw [← add_mul,S,one_mul])

theorem exists_anchored_max {d : ℕ} {base : List Row} (o : QVec d) (W : wellScoped d base)
    (B : BoundedRelaxation ⟨d,base⟩) (F : System (extendRat o) base) :
    ∃ p : Fin d→QVec d,(∀ j,System (extendRat (p j)) base ∧ ActivePoint base (p j)) ∧
      ∀ q : Fin d→QVec d,(∀ j,System (extendRat (q j)) base) →
        |(anchoredMatrix o q).det|≤|(anchoredMatrix o p).det| := by
  classical
  let t := (active_finite (d:=d) base W).toFinset
  have T (x : QVec d) : x∈t ↔ System (extendRat x) base ∧ ActivePoint base x := Set.Finite.mem_toFinset _
  let s := (Finset.univ : Finset (Fin d→↥t)).image (fun f j=>(f j).val)
  have S (q : Fin d→QVec d) : q∈s ↔ ∀ j,System (extendRat (q j)) base ∧ ActivePoint base (q j) := by
    constructor
    · intro H
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp H
      exact fun j=>(T _).mp (g j).prop
    · intro H
      exact Finset.mem_image.mpr ⟨fun j=>⟨q j,(T _).mpr (H j)⟩,Finset.mem_univ _,rfl⟩
  obtain ⟨y,Y,A⟩ := bounded_has_activePoint W B ⟨o,F⟩
  obtain ⟨p,P,M⟩ := Finset.exists_max_image s (fun q=>|(anchoredMatrix o q).det|)
    ⟨fun _=>y,(S _).mpr (fun _=>⟨Y,A⟩)⟩
  refine ⟨p,(S p).mp P,?_⟩
  suffices R : ∀ f : Finset (Fin d), ∀ q : Fin d→QVec d,
      (∀ j,System (extendRat (q j)) base) →
      (∀ j,j∉f → ActivePoint base (q j)) →
        |(anchoredMatrix o q).det|≤|(anchoredMatrix o p).det| by
    intro q Q
    exact R Finset.univ q Q (by simp)
  intro f
  induction f using Finset.induction_on with
  | empty =>
    intro q Q U
    exact M q ((S q).mpr fun j=>⟨Q j,U j (by simp)⟩)
  | insert i f N ih =>
    intro q Q U
    let inside (x : QVec d) := |(anchoredMatrix o (Function.update q i x)).det|≤|(anchoredMatrix o p).det|
    have C x y (a b : ℚ) (A : 0≤a) (B' : 0≤b) (L : a+b=1) (X : inside x) (Y : inside y) : inside (a•x+b•y) :=
      anchoredMix_det_le o q i x y a b _ A B' L X Y
    have H (x : QVec d) (X : System (extendRat x) base) (A : ActivePoint base x) : inside x := by
      apply ih
      · intro j
        by_cases J : j=i
        · subst j; simpa using X
        · simpa [Function.update_of_ne J] using Q j
      · intro j L
        by_cases J : j=i
        · subst j; simpa using A
        · have Z : j∉insert i f := by simp [J,L]
          simpa [Function.update_of_ne J] using U j Z
    have D := bounded_active_induction W B inside C H (q i) (Q i)
    simpa [inside] using D

/-- The max-volume choice automatically gives all barycentric coordinate
    bounds (even the sharper interval [-1,1] in this anchored chart). -/
theorem max_anchored_replacement {d : ℕ} {base : List Row} (o : QVec d) (p : Fin d→QVec d)
    (P : ∀ j,System (extendRat (p j)) base) (D : (anchoredMatrix o p).det≠0)
    (M : ∀ q : Fin d→QVec d,(∀ j,System (extendRat (q j)) base) →
      |(anchoredMatrix o q).det|≤|(anchoredMatrix o p).det|)
    (x : QVec d) (X : System (extendRat x) base) (j : Fin d) :
    |((anchoredMatrix o p)⁻¹.mulVec (x-o)) j|≤1 := by
  let A := anchoredMatrix o p
  let y := A⁻¹.mulVec (x-o)
  have Z : A.mulVec y=x-o := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D),Matrix.one_mulVec]
  have H : (fun k=>∑ i,y i • A k i)=x-o := by
    rw [← Z]
    funext k
    simp only [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  have B := M (Function.update p j x) (fun k=>by
    by_cases K : k=j
    · subst k; simpa using X
    · simpa [Function.update_of_ne K] using P k)
  rw [anchored_update] at B
  change |(A.updateCol j (x-o)).det|≤|A.det| at B
  have U := Matrix.det_updateCol_sum A j y
  rw [H,smul_eq_mul] at U
  rw [U,abs_mul] at B
  exact (mul_le_mul_iff_of_pos_right (abs_pos.mpr D)).mp (by simpa only [one_mul] using B)

#print axioms exists_anchored_max
#print axioms max_anchored_replacement
end BurningVerified.Symbolic.Refute.Transport
