import BandSchedule
import BandOffers

namespace BurningVerified.Symbolic
open Corridors CapacityList

variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

def OfferLayoutGood {q : ℕ} (tag : Fin q → Tag h c) (x r : Fin q → ℕ) : Prop :=
  (∀ a, ∃ i, ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i) ∧
  (∀ i, ∃ a, ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i)

theorem offerLayoutGood_iff {q : ℕ} (tag : Fin q → Tag h c) (x r : Fin q → ℕ) :
    OfferLayoutGood G tag x r ↔ layoutGood G tag x r := by
  have K (i : Fin q) (a : Fin h) : (0 < (layoutScore G tag i a).eval (layoutVal x r)) ↔
      ∃ R ∈ routes G (tag i) a, R.eval (x i) ≤ r i :=
    ball_mark_offer G ⟨tag i,.var (i,false),.var (i,true)⟩ (layoutVal x r) a
  simp only [OfferLayoutGood,layoutGood,K]

theorem fit_pointwise {m p : ℕ} (S : RSet m) {a b : Fin p → ℕ}
    (U : ∀ i, a i ≤ b i) (H : Fit S (List.ofFn b)) : Fit S (List.ofFn a) := by
  obtain ⟨O,A,B,C⟩ := (indexed_fit_iff _ _).mp H
  exact (indexed_fit_iff _ _).mpr ⟨O,A,B,fun i => (U i).trans (C i)⟩

/-- Demand variables need only majorize the true gaps. Their values do
    not have to identify a maximum over every route and ball. -/
def BandSymbolicFeasible (m : ℕ) : Prop :=
  ∃ q≤h, ∃ tag∈thinLayouts G q, ∃ x r : Fin q→ℕ,
    coordsValid G tag x ∧ strictCoord tag x ∧
    ∃ R : ∀ i, r i<m, Function.Injective r ∧ OfferLayoutGood G tag x r ∧
      ∃ d : Fin G.longCount → ℕ,
        (∀ j, d j ≤ G.len (G.longEquiv.symm j).val-1) ∧
        (∀ j, GapOffer G (layout tag) (layoutVal x r) (G.longEquiv.symm j).val (d j)) ∧
        packingDP (reserved R) (List.ofFn d) = true

theorem band_symbolic_iff :
    BandSymbolicFeasible G m ↔ ThinSymbolicFeasible G m := by
  constructor
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,F,d,_,A,B⟩
    refine ⟨q,H,tag,M,x,r,V,X,R,I,(offerLayoutGood_iff G ..).mp F,?_⟩
    apply (affineFeasible_iff _ _).mp
    apply fit_pointwise (reserved R) (fun j => (gap_offer_exact G ..).mp (A j))
    exact (packingDP_exact _ _).mp B
  · rintro ⟨q,H,tag,M,x,r,V,X,R,I,F,B⟩
    let d (j : Fin G.longCount) :=
      (gapExpr G (layout tag) (G.longEquiv.symm j).val).eval (layoutVal x r)
    refine ⟨q,H,tag,M,x,r,V,X,R,I,(offerLayoutGood_iff G ..).mpr F,d,?_,?_,?_⟩
    · intro j
      simp only [d,gapExpr,Expr.eval]
      omega
    · intro j
      exact (gap_offer_exact G ..).mpr le_rfl
    · exact (packingDP_exact _ _).mpr ((affineFeasible_iff _ _).mpr B)

theorem corridor_burning_band_iff (default : G.Home) :
    (∃ t≤m, ∃ ss, Legal G.Edge t ss ∧ ∀ v, Burned G.Edge t ss v) ↔
    BandSymbolicFeasible G m :=
  (corridor_burning_thin_symbolic_iff G default).trans (band_symbolic_iff G).symm

#print axioms fit_pointwise
#print axioms band_symbolic_iff
#print axioms corridor_burning_band_iff
end BurningVerified.Symbolic
