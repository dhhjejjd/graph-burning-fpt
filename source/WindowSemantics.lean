import AutoBand
import SliceModels
set_option maxHeartbeats 2600000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice
open Fourier

def level {n : ℕ} (a : Fin (n+1)→ℤ) (xs : List ℤ) : ℤ := dot (modelVal xs) (denseTerms a)

theorem before_int {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (xs : List ℤ) :
    (before a k).holds (modelVal xs) ↔ k≤level a xs := by
  unfold before high SparseRow.holds level
  change dot (modelVal xs) (scale (-1) (denseTerms a))≤ -(k-1+1) ↔ _
  rw [dot_scale]
  omega

theorem check_before {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) (xs : List ℤ) :
    check ⟨n+1,before a k::base⟩ xs=true ↔ check ⟨n+1,base⟩ xs=true ∧ k≤level a xs := by
  rw [check_iff,check_iff, List.forall_mem_cons,before_int]
  tauto

theorem check_active {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) (xs : List ℤ) :
    check ⟨n+1,activeRows a k base⟩ xs=true ↔ check ⟨n+1,base⟩ xs=true ∧ level a xs=k := by
  rw [check_iff,check_iff,activeRows,List.forall_mem_cons,List.forall_mem_cons,before_int]
  change (xs.length=n+1 ∧ level a xs≤k ∧ k≤level a xs ∧ _) ↔
    (xs.length=n+1 ∧ _) ∧ level a xs=k
  constructor
  · rintro ⟨H,L,U,B⟩
    exact ⟨⟨H,B⟩,le_antisymm L U⟩
  · rintro ⟨⟨H,B⟩,rfl⟩
    exact ⟨H,le_rfl,le_rfl,B⟩

/-- Exact model decomposition over the integer slices. Earlier right-branch
    guards are retained in the child matrices and are accounted for. -/
theorem windowChildren_model {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (size : ℕ) (P : divisor a=1) (W : wellScoped (n+1) base) :
    (∃ C∈windowChildren a base lo size, ∃ ys,check C ys=true) ↔
      ∃ xs,check ⟨n+1,base⟩ xs=true ∧ lo≤level a xs ∧ level a xs<lo+(size:ℤ) := by
  induction size generalizing base lo with
  | zero => simp [windowChildren]
  | succ size ih =>
    have W₁ : wellScoped (n+1) (before a lo::base) :=
      addScopedRow W _ (before_scope a lo)
    have W₂ : wellScoped (n+1) (activeRows a lo base) := addScopedRow W₁ _ (dense_scope a)
    have K := ih (before a lo::base) (lo+1) W₁
    simp only [windowChildren,List.mem_cons,exists_eq_or_imp]
    rw [K]
    constructor
    · rintro (⟨ys,Y⟩ | ⟨xs,X,L,U⟩)
      · have V := (check_active a lo base _).mp (recoverModel_checked a lo _ W₂ ys Y)
        exact ⟨_,V.1,by omega,by omega⟩
      · have J := (check_before a lo base xs).mp X
        exact ⟨xs,J.1,by omega,by omega⟩
    · rintro ⟨xs,X,L,U⟩
      by_cases E : level a xs=lo
      · left
        have V := (check_active a lo base xs).mpr ⟨X,E⟩
        exact ⟨_,projectModel_checked a lo 0 1 _ P W₂ (activeSigns a lo base) xs V⟩
      · right
        exact ⟨xs,(check_before a lo base xs).mpr ⟨X,L⟩,by omega,by omega⟩

theorem lin_int (v : ℕ→ℤ) (ts : List (Term ℕ)) :
    lin (fun i=>(v i:ℚ)) ts=(dot v ts:ℚ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (t.2:ℚ)*(v t.1:ℚ)+lin (fun i=>(v i:ℚ)) ts=((t.2*v t.1+dot v ts:ℤ):ℚ)
    rw [Int.cast_add,Int.cast_mul,ih]

theorem check_rational_model (A : Numbered) (xs : List ℤ) (H : check A xs=true) :
    System (fun i=>(modelVal xs i:ℚ)) A.rows := by
  intro r R
  have X := ((check_iff _ _).mp H).2 r R
  unfold Holds
  rw [lin_int]
  exact_mod_cast (show dot (modelVal xs) r.terms≤r.rhs from X)

theorem complete_band_model_iff {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row)
    (P : divisor a=1) (W : wellScoped (n+1) base)
    (F : (directionBand ⟨n+1,base⟩ (denseTerms a)).empty=false) (lo hi : ℤ)
    (E : (directionBand ⟨n+1,base⟩ (denseTerms a)).finiteLevels=some (lo,hi)) :
    (∃ xs,check ⟨n+1,base⟩ xs=true) ↔
      ∃ C∈windowChildren a base lo (windowCount lo hi),∃ ys,check C ys=true := by
  rw [windowChildren_model a base lo _ P W]
  have K := (directionBand ⟨n+1,base⟩ (denseTerms a)).gap_count lo hi E F
  constructor
  · rintro ⟨xs,X⟩
    have J : ∃ v,System v base ∧ lin v (denseTerms a)=(level a xs:ℚ) :=
      ⟨_,check_rational_model ⟨n+1,base⟩ xs X,lin_int _ _⟩
    have V := (directionBand_levels _ _ W (dense_scope a) F lo hi (level a xs) E).mp J
    refine ⟨xs,X,V.1,?_⟩
    rw [windowCount_end lo hi (by omega)]
    omega
  · rintro ⟨xs,X,_,_⟩
    exact ⟨xs,X⟩

#print axioms windowChildren_model
#print axioms complete_band_model_iff
end BurningVerified.Symbolic.Refute.Transport
