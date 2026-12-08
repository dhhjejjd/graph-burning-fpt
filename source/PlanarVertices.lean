import PlanarProposer
import WindowTriangle
set_option maxHeartbeats 4200000

namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport

def dotQ (d p : Q2) : ℚ := d.1*p.1+d.2*p.2
def negateQ (d : Q2) : Q2 := (-d.1,-d.2)
def rowNorm (r : QRow) : Q2 := (r.1,r.2.1)
def rowRhs (r : QRow) : ℚ := r.2.2
def rowValue (r : QRow) (p : Q2) : ℚ := dotQ (rowNorm r) p
def Feas (rows : List QRow) (p : Q2) : Prop := ∀ r∈rows,rowValue r p≤rowRhs r
def QBound (rows : List QRow) : Prop :=
  ∃ K : ℚ,0≤K ∧ ∀ p,Feas rows p → |p.1|≤K ∧ |p.2|≤K

theorem meets_exact (rows : List QRow) (p : Q2) : meets rows p=true ↔ Feas rows p := by
  simp [meets,Feas,rowValue,rowNorm,dotQ,rowRhs,List.all_eq_true]

def pointVal (p : Q2) (i : ℕ) : ℚ := if i=0 then p.1 else p.2

theorem input_point (base : List Row) (W : wellScoped 2 base) (p : Q2) :
    Feas (base.map rowData) p ↔ System (pointVal p) base := by
  have S (r : Row) (R : r∈base) :
      rowValue (rowData r) p=lin (pointVal p) r.terms := by
    rw [lin_two r.terms (W r R)]
    simp [rowValue,rowData,rowNorm,dotQ,pointVal]
  constructor
  · intro H r R
    have E := H (rowData r) (List.mem_map.mpr ⟨r,R,rfl⟩)
    rw [S r R] at E
    exact E
  · rintro H _ R
    obtain ⟨r,R,rfl⟩ := List.mem_map.mp R
    rename_i R'
    rw [S r R']
    exact H _ R'

theorem bounded_points (base : List Row) (W : wellScoped 2 base)
    (B : BoundedRelaxation ⟨2,base⟩) : QBound (base.map rowData) := by
  obtain ⟨K,H,T⟩ := B
  refine ⟨K,H,?_⟩
  intro p P
  have E := T (pointVal p) ((input_point base W p).mp P)
  exact ⟨E 0 (show 0<2 by decide),E 1 (show 1<2 by decide)⟩

def moveQ (p d : Q2) (t : ℚ) : Q2 := (p.1+t*d.1,p.2+t*d.2)

theorem dot_move (c p d : Q2) (t : ℚ) :
    dotQ c (moveQ p d t)=dotQ c p+t*dotQ c d := by
  unfold dotQ moveQ; ring

theorem row_move (r : QRow) (p d : Q2) (t : ℚ) :
    rowValue r (moveQ p d t)=rowValue r p+t*rowValue r d :=
  dot_move (rowNorm r) p d t

theorem escaped_coord (p d K : ℚ) (D : d≠0) (B : 0≤K) :
    ∃ t : ℚ,0≤t ∧ K < |p+t*d| := by
  let t := (K+|p|+1)/|d|
  have T : 0≤t := div_nonneg (by positivity) (abs_nonneg d)
  have E : t*|d|=K+|p|+1 := div_mul_cancel₀ _ (abs_ne_zero.mpr D)
  have A := abs_add_le (p+t*d) (-p)
  have J : p+t*d+-p=t*d := by ring
  rw [J,abs_mul,abs_of_nonneg T,E,abs_neg] at A
  exact ⟨t,T,by linarith only [A]⟩

/-- Move from any feasible point in any nonzero direction until a row having
    strictly positive slope is active. Boundedness rules out an empty upper
    bound list, not just the absence of an enumerated pair intersection. -/
theorem line_exit (rows : List QRow) (p d : Q2) (P : Feas rows p) (D : d≠(0,0))
    (B : QBound rows) :
    ∃ t : ℚ,0≤t ∧ Feas rows (moveQ p d t) ∧
      ∃ r∈rows,0<rowValue r d ∧ rowValue r (moveQ p d t)=rowRhs r := by
  let upp := rows.filter (fun r=>decide (0<rowValue r d))
  let dist := fun r=>(rowRhs r-rowValue r p)/rowValue r d
  have UP (r : QRow) (R : r∈upp) : r∈rows ∧ 0<rowValue r d := by
    obtain ⟨L,M⟩ := List.mem_filter.mp R
    exact ⟨L,of_decide_eq_true M⟩
  have A (t : ℚ) (T : 0≤t) (X : ∀ r∈upp,t≤dist r) : Feas rows (moveQ p d t) := by
    intro r R
    rw [row_move]
    have J := P r R
    by_cases H : 0<rowValue r d
    · have Q := (le_div_iff₀ H).mp (X r (List.mem_filter.mpr ⟨R,decide_eq_true H⟩))
      linarith
    · have Q := mul_nonpos_of_nonneg_of_nonpos T (le_of_not_gt H)
      linarith
  cases K : (upp.map dist).min? with
  | none =>
    have E : upp=[] := by simpa using List.min?_eq_none_iff.mp K
    obtain ⟨b,H,T⟩ := B
    exfalso
    by_cases F : d.1=0
    · have V : d.2≠0 := fun Z=>D (Prod.ext F Z)
      obtain ⟨t,T0,C⟩ := escaped_coord p.2 d.2 b V H
      exact (not_lt_of_ge (T _ (A t T0 (by simp [E]))).2) C
    · obtain ⟨t,T0,C⟩ := escaped_coord p.1 d.1 b F H
      exact (not_lt_of_ge (T _ (A t T0 (by simp [E]))).1) C
  | some t =>
    obtain ⟨M,G⟩ := List.min?_eq_some_iff.mp K
    obtain ⟨r,R,H⟩ := List.mem_map.mp M
    obtain ⟨U,C⟩ := UP r R
    have T : 0≤t := H ▸ div_nonneg (sub_nonneg.mpr (P r U)) C.le
    refine ⟨t,T,A t T (fun r R=>G _ (List.mem_map.mpr ⟨r,R,rfl⟩)),r,U,C,?_⟩
    rw [row_move,← H]
    change rowValue r p+(rowRhs r-rowValue r p)/rowValue r d*rowValue r d=rowRhs r
    rw [div_mul_cancel₀ _ C.ne',add_sub_cancel]

theorem dot_negate (c d : Q2) : dotQ c (negateQ d)= -dotQ c d := by unfold dotQ negateQ; ring

def growing (c d : Q2) : Q2 := if 0≤dotQ c d then d else negateQ d

theorem growing_nonneg (c d : Q2) : 0≤dotQ c (growing c d) := by
  unfold growing
  split
  · assumption
  · rename_i H
    rw [dot_negate]
    exact neg_nonneg.mpr (le_of_not_ge H)

theorem growing_nz (c d : Q2) (H : d≠(0,0)) : growing c d≠(0,0) := by
  unfold growing
  split
  · exact H
  · intro E
    apply H
    have L := congrArg Prod.fst E
    have R := congrArg Prod.snd E
    exact Prod.ext (by simpa [negateQ] using L) (by simpa [negateQ] using R)

def tangentQ (r : QRow) : Q2 := (-(r.2.1:ℚ),(r.1:ℚ))

theorem tangent_zero (r : QRow) (c : Q2) : rowValue r (growing c (tangentQ r))=0 := by
  have E : dotQ (rowNorm r) (tangentQ r)=0 := by
    unfold dotQ rowNorm tangentQ
    ring
  unfold growing rowValue
  split
  · exact E
  · rw [dot_negate,E,neg_zero]

theorem tangent_nz (r : QRow) (d : Q2) (D : 0<rowValue r d) : tangentQ r≠(0,0) := by
  intro E
  have L : (r.1:ℚ)=0 := congrArg Prod.snd E
  have R : -(r.2.1:ℚ)=0 := congrArg Prod.fst E
  have F : (r.2.1:ℚ)=0 := neg_eq_zero.mp R
  simp [rowValue,dotQ,rowNorm,L,F] at D

theorem tangent_independent (r s : QRow) (c : Q2)
    (H : 0<rowValue s (growing c (tangentQ r))) :
    r.1*s.2.1-r.2.1*s.1≠0 := by
  intro E
  have D : (r.1:ℚ)*(s.2.1:ℚ)-(r.2.1:ℚ)*(s.1:ℚ)=0 := by exact_mod_cast E
  have Z : dotQ (rowNorm s) (tangentQ r)=0 := by
    unfold dotQ rowNorm tangentQ
    linarith only [D]
  unfold rowValue growing at H
  split at H
  · simp [Z] at H
  · simp [dot_negate,Z] at H

theorem intersect_of_tight (r s : QRow) (p : Q2)
    (D : r.1*s.2.1-r.2.1*s.1≠0)
    (R : rowValue r p=rowRhs r) (S : rowValue s p=rowRhs s) :
    intersect r s=some p := by
  rcases r with ⟨a,b,c⟩
  rcases s with ⟨d,e,f⟩
  change a*e-b*d≠0 at D
  change (a:ℚ)*p.1+(b:ℚ)*p.2=c at R
  change (d:ℚ)*p.1+(e:ℚ)*p.2=f at S
  have N : ((a*e-b*d:ℤ):ℚ)≠0 := by exact_mod_cast D
  unfold intersect
  simp only [if_neg D,Option.some.injEq]
  apply Prod.ext
  · apply (div_eq_iff N).mpr
    push_cast
    have A := congrArg (fun x : ℚ=>(e:ℚ)*x) R
    have B := congrArg (fun x : ℚ=>(b:ℚ)*x) S
    nlinarith only [A,B]
  · apply (div_eq_iff N).mpr
    push_cast
    have A := congrArg (fun x : ℚ=>(d:ℚ)*x) R
    have B := congrArg (fun x : ℚ=>(a:ℚ)*x) S
    nlinarith only [A,B]

/-- The enumerated feasible pair intersections suffice for every rational
    linear objective, even if the bounded input is a line or a point. -/
theorem vertex_dominates (rows : List QRow) (B : QBound rows) (p c : Q2)
    (P : Feas rows p) : ∃ q∈vertices rows,dotQ c p≤dotQ c q := by
  let d := growing c (1,0)
  obtain ⟨t,T,U,r,R,V,E⟩ := line_exit rows p d P
    (growing_nz c (1,0) (by decide)) B
  let x := moveQ p d t
  have D1 : dotQ c p≤dotQ c x := by
    rw [show x=moveQ p d t from rfl,dot_move]
    exact le_add_of_nonneg_right (mul_nonneg T (growing_nonneg _ _))
  let e := growing c (tangentQ r)
  obtain ⟨h,H,Y,s,S,Z,Q⟩ := line_exit rows x e U
    (growing_nz c (tangentQ r) (tangent_nz r d V)) B
  let y := moveQ x e h
  have D2 : dotQ c x≤dotQ c y := by
    calc
      dotQ c x≤dotQ c x+h*dotQ c e := le_add_of_nonneg_right (mul_nonneg H (growing_nonneg _ _))
      _=dotQ c y := (dot_move c x e h).symm
  have F : rowValue r y=rowRhs r := by
    rw [show y=moveQ x e h from rfl,row_move,tangent_zero,mul_zero,add_zero]
    exact E
  have J := intersect_of_tight r s y (tangent_independent r s c Z) F Q
  refine ⟨y,?_,D1.trans D2⟩
  unfold vertices
  rw [List.mem_eraseDups]
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨r,R,List.mem_filterMap.mpr ⟨s,S,J⟩⟩,(meets_exact rows y).mpr Y⟩

theorem vertex_admissible (rows : List QRow) (p : Q2) (H : p∈vertices rows) : Feas rows p := by
  unfold vertices at H
  exact (meets_exact _ _).mp (List.mem_filter.mp (List.mem_eraseDups.mp H)).2

#print axioms vertex_dominates
end BurningVerified.Symbolic.Refute.Planar
