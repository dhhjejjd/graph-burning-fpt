import GramCorrection3
import SpatialLLLProposer
set_option maxHeartbeats 3000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def add3 (a b : Q3) : Q3 := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def tetPlace (T : Tet) (w : Q3) : Q3 :=
  add3 T.p₀ (qsum3 T.first T.second T.third w)

theorem tetPlace_objective (T : Tet) (w a : Q3) :
    dotQ a (tetPlace T w)=dotQ a T.p₀+dotQ (transposeT T a) w := by
  unfold tetPlace add3 transposeT qsum3 dotQ
  ring

theorem tetPlace_feasible (rs : List QRow) (T : Tet) (w : Q3)
    (P : Feas rs T.p₀) (Q : Feas rs T.p₁) (R : Feas rs T.p₂) (S : Feas rs T.p₃)
    (X : 0≤w.1) (Y : 0≤w.2.1) (Z : 0≤w.2.2) (K : w.1+w.2.1+w.2.2≤1) :
    Feas rs (tetPlace T w) := by
  intro r I
  have A := mul_le_mul_of_nonneg_left (P r I) (show 0≤1-w.1-w.2.1-w.2.2 by linarith only [K])
  have B := mul_le_mul_of_nonneg_left (Q r I) X
  have C := mul_le_mul_of_nonneg_left (R r I) Y
  have D := mul_le_mul_of_nonneg_left (S r I) Z
  have J : rowValue r (tetPlace T w) =
      (1-w.1-w.2.1-w.2.2)*rowValue r T.p₀+w.1*rowValue r T.p₁+
      w.2.1*rowValue r T.p₂+w.2.2*rowValue r T.p₃ := by
    unfold rowValue tetPlace add3 qsum3 Tet.first Tet.second Tet.third subQ dotQ
    ring
  rw [J]
  nlinarith only [A,B,C,D]

theorem Basis3.transpose_det (U : Basis3) :
    let V : Basis3 := ⟨(U.u.1,U.v.1,U.w.1),(U.u.2.1,U.v.2.1,U.w.2.1),(U.u.2.2,U.v.2.2,U.w.2.2)⟩
    V.det=U.det := by
  unfold Basis3.det zdet3
  dsimp only
  ring

def Basis3.transpose (U : Basis3) : Basis3 :=
  ⟨(U.u.1,U.v.1,U.w.1),(U.u.2.1,U.v.2.1,U.w.2.1),(U.u.2.2,U.v.2.2,U.w.2.2)⟩

theorem Basis3.transpose_unimodular (U : Basis3) (D : U.Unimodular) : U.transpose.Unimodular := by
  unfold Basis3.Unimodular at *
  have E : U.transpose.det=U.det := U.transpose_det
  rw [E]
  exact D

theorem dot_rounded (x : ℚ) : |(roundRat x:ℚ)-x|≤1/2 := by
  have G := floorR_sandwich (x+1/2)
  apply abs_le.mpr
  exact ⟨by linarith only [G.2,show (roundRat x:ℚ)=((x+1/2).floor:ℚ) from rfl],
    by linarith only [G.1,show (roundRat x:ℚ)=((x+1/2).floor:ℚ) from rfl]⟩

theorem equal_coordinates (U : Basis3) (D : U.Unimodular) (p q : Q3)
    (A : dotQ (rat3 U.u) p=dotQ (rat3 U.u) q)
    (B : dotQ (rat3 U.v) p=dotQ (rat3 U.v) q)
    (C : dotQ (rat3 U.w) p=dotQ (rat3 U.w) q) : p=q := by
  have H (a : Z3) : dotQ (rat3 a) p=dotQ (rat3 a) q := by
    rw [← basis3_surjective U D a]
    change dotQ (rat3 (zsum3 U.u U.v U.w (U.coord a))) p=dotQ (rat3 (zsum3 U.u U.v U.w (U.coord a))) q
    rw [rat_zsum3,dot_comb_left,dot_comb_left,A,B,C]
  have X := H (1,0,0)
  have Y := H (0,1,0)
  have Z := H (0,0,1)
  exact extQ (by simpa [rat3,dotQ] using X) (by simpa [rat3,dotQ] using Y) (by simpa [rat3,dotQ] using Z)

theorem transpose_dot_rat (U : Basis3) (v : Z3) :
    rat3 (U.transpose.linear v)=
        (dotQ (rat3 U.u) (rat3 v),dotQ (rat3 U.v) (rat3 v),dotQ (rat3 U.w) (rat3 v)) := by
  apply extQ <;> unfold Basis3.transpose Basis3.linear zsum3 rat3 dotQ
  all_goals push_cast; ring

#print axioms tetPlace_feasible
#print axioms equal_coordinates
end BurningVerified.Symbolic.Refute.Spatial
