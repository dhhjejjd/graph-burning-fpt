import TightHull
set_option maxHeartbeats 1700000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def detectsTight (A : Numbered) (r : Row) : Bool :=
  decide ((directionBand A r.terms).lower=some (r.rhs:ℚ))

def tightRows (A : Numbered) : List Row :=
  if scopeCheck A.width A.rows then A.rows.filter (detectsTight A) else []

theorem detectsTight_exact (A : Numbered) (r : Row) (R : r∈A.rows)
    (W : wellScoped A.width A.rows) (F : RationalFeasible A.rows) :
    detectsTight A r=true ↔ Tight A.rows r := by
  let B := directionBand A r.terms
  have T := directionBand_exact A r.terms W (W r R)
  change decide (B.lower=some (r.rhs:ℚ))=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro L v V
    have P := (T _).mpr ⟨v,V,rfl⟩
    exact le_antisymm (V r R) (P.2.1 _ L)
  · intro E
    obtain ⟨v,V⟩ := F
    have P : B.Contains (r.rhs:ℚ) := (T _).mpr ⟨v,V,E v V⟩
    have H (x : ℚ) (X : B.Contains x) : x=(r.rhs:ℚ) := by
      obtain ⟨w,W',Q⟩ := (T x).mp X
      exact Q.symm.trans (E w W')
    cases L : B.lower with
    | none =>
      have K : B.Contains ((r.rhs:ℚ)-1) := by
        refine ⟨P.1,by simp [L],fun u U=>?_⟩
        exact (sub_le_self _ (by norm_num)).trans (P.2.2 _ U)
      have J := H _ K
      linarith
    | some l =>
      have K : B.Contains l := by
        refine ⟨P.1,by simp [L], fun u U=>?_⟩
        exact (P.2.1 _ L).trans (P.2.2 _ U)
      rw [H l K]

theorem tightRows_exact (A : Numbered) (r : Row) (W : wellScoped A.width A.rows)
    (F : RationalFeasible A.rows) :
    r∈tightRows A ↔ r∈A.rows ∧ Tight A.rows r := by
  rw [tightRows,if_pos ((scoped_exact _ _).mpr W),List.mem_filter]
  constructor
  · rintro ⟨R,T⟩
    exact ⟨R,(detectsTight_exact A r R W F).mp T⟩
  · rintro ⟨R,T⟩
    exact ⟨R,(detectsTight_exact A r R W F).mpr T⟩

theorem detected_affine_hull (A : Numbered) (W : wellScoped A.width A.rows)
    (F : RationalFeasible A.rows) (x : ℕ→ℚ) :
    (∀ r∈tightRows A,lin x r.terms=(r.rhs:ℚ)) ↔ AllAffineEqualities A.rows x := by
  rw [← tightHull_exact A.rows F x]
  constructor
  · intro H r R T
    exact H r ((tightRows_exact A r W F).mpr ⟨R,T⟩)
  · intro H r R
    obtain ⟨V,T⟩ := (tightRows_exact A r W F).mp R
    exact H r V T

#print axioms tightRows_exact
#print axioms detected_affine_hull
end BurningVerified.Symbolic.Refute.Transport
