import MeasuredSpatialScan
set_option maxHeartbeats 1800000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def identity3 : Basis3 := ⟨(1,0,0),(0,1,0),(0,0,1)⟩

def subZ3 (a : Z3) (q : ℤ) (b : Z3) : Z3 :=
  (a.1-q*b.1,a.2.1-q*b.2.1,a.2.2-q*b.2.2)

def roundRat (x : ℚ) : ℤ := (x+1/2).floor

/-- Standard consecutive size reduction / Lovasz swaps, with a fuel
    guard. The optional result is never trusted: exact checks below
    verify both the unimodular determinant and the reduced metric. -/
def lllPropose (T : Tet) : ℕ → Bool → Basis3 → Option Basis3
  | 0,_,_ => none
  | fuel+1,second,U =>
    if second then
      let G := measuredGram T U
      let V := {U with w := subZ3 U.w (roundRat G.mu₂₃) U.v}
      let J := measuredGram T V
      let R := {V with w := subZ3 V.w (roundRat J.mu₁₃) V.u}
      let M := (measuredGram T R).metric
      if M.g₃ < (3/4-M.m₂₃^2)*M.g₂ then
        lllPropose T fuel false ⟨R.u,R.w,R.v⟩
      else some R
    else
      let G := measuredGram T U
      let V := {U with v := subZ3 U.v (roundRat G.mu₁₂) U.u}
      let M := (measuredGram T V).metric
      if M.g₂ < (3/4-M.m₁₂^2)*M.g₁ then
        lllPropose T fuel false ⟨V.v,V.u,V.w⟩
      else lllPropose T fuel true V

def tryNative3 (fuel : ℕ) (base : List Row) : Option Z3 :=
  let T := bestTet (vertices (base.map rowData))
  if 0<T.score then do
    let U ← lllPropose T fuel false identity3
    tryMeasured3 base U
  else none

theorem tryNative3_exact (fuel : ℕ) (base : List Row)
    (W : wellScoped 3 base) (B : BoundedRelaxation ⟨3,base⟩) (a : Z3)
    (Q : tryNative3 fuel base=some a) :
    let ps := vertices (base.map rowData)
    a≠(0,0,0) ∧ ∀ b : Z3,b≠(0,0,0) → spatialWidth ps (rat3 a)≤spatialWidth ps (rat3 b) := by
  unfold tryNative3 at Q
  dsimp only at Q
  split at Q
  · obtain ⟨U,_,H⟩ := Option.bind_eq_some_iff.mp Q
    exact tryMeasured3_exact base U W B a H
  · contradiction

end BurningVerified.Symbolic.Refute.Spatial
