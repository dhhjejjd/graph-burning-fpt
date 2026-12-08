import SpatialFind
set_option maxHeartbeats 1600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

def coordinateBand (A : Numbered) (i : ℕ) : RationalBand := directionBand A [(i,1)]

def endpointsSet (B : RationalBand) : Bool := B.lower.isSome && B.upper.isSome

def boundsCheck (A : Numbered) : Bool :=
  (List.range A.width).all (fun i=>endpointsSet (coordinateBand A i))

theorem checked_bounds (A : Numbered) (W : wellScoped A.width A.rows)
    (H : boundsCheck A=true) : BoundedRelaxation A := by
  let size := fun i : ℕ =>
    |((coordinateBand A i).lower.getD 0)|+|((coordinateBand A i).upper.getD 0)|
  have S (i : ℕ) : 0≤size i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let mx := (List.range A.width).foldr (fun i acc => max (size i) acc) 0
  have M (js : List ℕ) : 0 ≤ js.foldr (fun i acc=>max (size i) acc) 0 ∧
      ∀ i ∈ js, size i ≤ js.foldr (fun i acc=>max (size i) acc) 0 := by
    induction js with
    | nil => simp
    | cons i js ih =>
      refine ⟨(S i).trans (le_max_left _ _),?_⟩
      intro j J
      rcases List.mem_cons.mp J with rfl|J
      · exact le_max_left _ _
      · exact (ih.2 _ J).trans (le_max_right _ _)
  refine ⟨mx,(M _).1,?_⟩
  intro v V i I
  let X := coordinateBand A i
  have Q : endpointsSet X=true := List.all_eq_true.mp H i (List.mem_range.mpr I)
  cases L : X.lower with
  | none => simp [endpointsSet,L] at Q
  | some l =>
    cases U : X.upper with
    | none => simp [endpointsSet,U] at Q
    | some u =>
      have E : X.Contains (v i) := by
        apply (directionBand_exact A [(i,1)] W (by simpa using I) _).mpr
        exact ⟨v,V,by simp [lin]⟩
      have a := E.2.1 l L
      have b := E.2.2 u U
      have w : |v i|≤|l|+|u| := by
        apply abs_le.mpr
        exact ⟨by linarith only [a,neg_abs_le l,abs_nonneg u],
          by linarith only [b,le_abs_self u,abs_nonneg l]⟩
      have J : size i=|l|+|u| := by dsimp [size]; rw [show coordinateBand A i=X from rfl,L,U]; rfl
      rw [← J] at w
      exact w.trans ((M _).2 i (List.mem_range.mpr I))

theorem boundsCheck_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (F : RationalFeasible A.rows) : boundsCheck A=true ↔ BoundedRelaxation A := by
  constructor
  · exact checked_bounds A W
  · intro H
    apply List.all_eq_true.mpr
    intro i I
    have K := List.mem_range.mp I
    have T : ∀ t∈([(i,1)] : List (Term ℕ)),t.1<A.width := by simpa using K
    have X : (coordinateBand A i).empty=false := by
      obtain ⟨v,V⟩ := F
      have E := (directionBand_exact A [(i,1)] W T _).mpr ⟨v,V,rfl⟩
      have NE := not_not_intro (show ∃ x,(coordinateBand A i).Contains x from ⟨_,E⟩)
      apply Bool.eq_false_iff.mpr
      exact fun Z=>NE ((RationalBand.empty_exact _).mp Z)
    obtain ⟨lo,hi,E⟩ := bounded_finiteLevels A [(i,1)] H W T X
    obtain ⟨l,u,L,U,_,_⟩ := ((coordinateBand A i).finiteLevels_spec _ _).mp E
    simp [endpointsSet,L,U]

inductive WidthStatus where
  | rationalEmpty
  | unbounded
  | noShort
  | narrow (a : Fin 3→ℤ)

def widthStatus (base : List Row) (k : ℕ) : WidthStatus :=
  if (completeProducer ⟨3,base⟩).isSome then .rationalEmpty
  else if boundsCheck ⟨3,base⟩ then
    match findSpatial base k with
    | none => .noShort
    | some a => .narrow a
  else .unbounded

def WidthStatus.Spec (base : List Row) (k : ℕ) : WidthStatus→Prop
  | .rationalEmpty => ¬RationalFeasible base
  | .unbounded => RationalFeasible base ∧ ¬BoundedRelaxation ⟨3,base⟩
  | .noShort => RationalFeasible base ∧ BoundedRelaxation ⟨3,base⟩ ∧
      ¬∃ a : Fin 3→ℤ,(∃ i,a i≠0) ∧ HasShort base a k
  | .narrow a => RationalFeasible base ∧ BoundedRelaxation ⟨3,base⟩ ∧
      Lattice.divisor a=1 ∧ HasShort base a k

theorem widthStatus_sound (base : List Row) (k : ℕ) (K : 0<k) (W : wellScoped 3 base) :
    (widthStatus base k).Spec base k := by
  unfold widthStatus
  let A : Numbered := ⟨3,base⟩
  cases E : completeProducer A with
  | some p =>
    exact (completeProducer_exact A W).mp ⟨p,E⟩
  | none =>
    have F : RationalFeasible base := by
      by_contra D
      obtain ⟨p,P⟩ := (completeProducer_exact A W).mpr D
      simp [E] at P
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    split
    · rename_i J
      have B : BoundedRelaxation A := checked_bounds A W J
      cases X : findSpatial base k with
      | none =>
        refine ⟨F,B,?_⟩
        rintro ⟨a,N,H⟩
        obtain ⟨c,C⟩ := findSpatial_complete base W B F k K a N H
        simp [X] at C
      | some a => exact ⟨F,B,findSpatial_sound base W B F k a X⟩
    · rename_i N
      exact ⟨F,fun B=>N ((boundsCheck_exact A W F).mpr B)⟩

#print axioms widthStatus_sound
#print axioms checked_bounds
#print axioms boundsCheck_exact
end BurningVerified.Symbolic.Refute.Spatial
