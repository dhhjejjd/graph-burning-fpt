import PlanarVertices
import SpatialAuto
set_option maxHeartbeats 5000000

namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

abbrev Q3 := ℚ × ℚ × ℚ
abbrev QRow := Q3 × ℚ

def dotQ (d p : Q3) : ℚ := d.1*p.1+d.2.1*p.2.1+d.2.2*p.2.2
def negateQ (d : Q3) : Q3 := (-d.1,-d.2.1,-d.2.2)
def rowNorm (r : QRow) : Q3 := r.1
def rowRhs (r : QRow) : ℚ := r.2
def rowValue (r : QRow) (p : Q3) : ℚ := dotQ (rowNorm r) p
def Feas (rows : List QRow) (p : Q3) : Prop := ∀ r∈rows,rowValue r p≤rowRhs r
def QBound (rows : List QRow) : Prop :=
  ∃ K : ℚ,0≤K ∧ ∀ p,Feas rows p → |p.1|≤K ∧ |p.2.1|≤K ∧ |p.2.2|≤K

def meets (rows : List QRow) (p : Q3) : Bool :=
  rows.all (fun r => decide (rowValue r p ≤ rowRhs r))

theorem meets_exact (rows : List QRow) (p : Q3) : meets rows p=true ↔ Feas rows p := by
  simp [meets,Feas,List.all_eq_true]

theorem extQ {p q : Q3} (a : p.1=q.1) (b : p.2.1=q.2.1) (c : p.2.2=q.2.2) : p=q :=
  Prod.ext a (Prod.ext b c)

def moveQ (p d : Q3) (t : ℚ) : Q3 := (p.1+t*d.1,p.2.1+t*d.2.1,p.2.2+t*d.2.2)

theorem dot_move (c p d : Q3) (t : ℚ) :
    dotQ c (moveQ p d t)=dotQ c p+t*dotQ c d := by
  unfold dotQ moveQ; ring

theorem row_move (r : QRow) (p d : Q3) (t : ℚ) :
    rowValue r (moveQ p d t)=rowValue r p+t*rowValue r d :=
  dot_move (rowNorm r) p d t

/-- Move from any feasible point in any nonzero direction until a row having
    strictly positive slope is active. Boundedness rules out an empty upper
    bound list, not just the absence of an enumerated pair intersection. -/
theorem line_exit (rows : List QRow) (p d : Q3) (P : Feas rows p) (D : d≠(0,0,0))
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
    · by_cases G : d.2.1=0
      · have V : d.2.2≠0 := fun Z=>D (extQ F G Z)
        obtain ⟨t,T0,C⟩ := Planar.escaped_coord p.2.2 d.2.2 b V H
        exact (not_lt_of_ge (T _ (A t T0 (by simp [E]))).2.2) C
      · obtain ⟨t,T0,C⟩ := Planar.escaped_coord p.2.1 d.2.1 b G H
        exact (not_lt_of_ge (T _ (A t T0 (by simp [E]))).2.1) C
    · obtain ⟨t,T0,C⟩ := Planar.escaped_coord p.1 d.1 b F H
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

theorem dot_negate (c d : Q3) : dotQ c (negateQ d)= -dotQ c d := by unfold dotQ negateQ; ring

def growing (c d : Q3) : Q3 := if 0≤dotQ c d then d else negateQ d

theorem growing_nonneg (c d : Q3) : 0≤dotQ c (growing c d) := by
  unfold growing
  split
  · assumption
  · rename_i H
    rw [dot_negate]
    exact neg_nonneg.mpr (le_of_not_ge H)

theorem growing_nz (c d : Q3) (H : d≠(0,0,0)) : growing c d≠(0,0,0) := by
  unfold growing
  split
  · exact H
  · intro E
    apply H
    apply extQ
    · simpa [negateQ] using congrArg (fun v : Q3 => v.1) E
    · simpa [negateQ] using congrArg (fun v : Q3 => v.2.1) E
    · simpa [negateQ] using congrArg (fun v : Q3 => v.2.2) E

def tangent (r : Q3) : Q3 :=
  if r.1=0 then (1,0,0) else (-r.2.1,r.1,0)

theorem tangent_nz (r : Q3) : tangent r ≠ (0,0,0) := by
  unfold tangent
  split
  · decide
  · intro H
    exact ‹r.1 ≠ 0› (congrArg (fun x : Q3 => x.2.1) H)

theorem tangent_zero (r : Q3) : dotQ r (tangent r) = 0 := by
  unfold tangent
  split
  · rename_i E
    simp [dotQ,E]
  · unfold dotQ
    ring

def cross (p q : Q3) : Q3 :=
  (p.2.1*q.2.2-p.2.2*q.2.1, p.2.2*q.1-p.1*q.2.2, p.1*q.2.1-p.2.1*q.1)

theorem cross_left (r s : Q3) : dotQ r (cross r s) = 0 := by
  unfold dotQ cross
  ring

theorem cross_right (r s : Q3) : dotQ s (cross r s) = 0 := by
  unfold dotQ cross
  ring

theorem nz_of_pos (r d : Q3) (H : 0 < dotQ r d) : r ≠ (0,0,0) := by
  intro E
  subst r
  simp [dotQ] at H

theorem grow_orth (r c d : Q3) (H : dotQ r d = 0) : dotQ r (growing c d)=0 := by
  unfold growing
  split
  · exact H
  · rw [dot_negate,H,neg_zero]

theorem cross_independent (r s d : Q3) (N : r ≠ (0,0,0))
    (D : dotQ r d = 0) (H : dotQ s d ≠ 0) : cross r s ≠ (0,0,0) := by
  intro E
  have A : r.2.1*s.2.2-r.2.2*s.2.1 = 0 := congrArg (fun v : Q3 => v.1) E
  have B : r.2.2*s.1-r.1*s.2.2 = 0 := congrArg (fun v : Q3 => v.2.1) E
  have C : r.1*s.2.1-r.2.1*s.1 = 0 := congrArg (fun v : Q3 => v.2.2) E
  have X : r.1 * dotQ s d = 0 := by
    unfold dotQ at D ⊢
    calc
      _ = s.1 * (r.1*d.1+r.2.1*d.2.1+r.2.2*d.2.2) - d.2.2 * (r.2.2*s.1-r.1*s.2.2) + d.2.1 * (r.1*s.2.1-r.2.1*s.1) := by ring
      _ = 0 := by rw [D,B,C]; ring
  have Y : r.2.1 * dotQ s d = 0 := by
    unfold dotQ at D ⊢
    calc
      _ = s.2.1 * (r.1*d.1+r.2.1*d.2.1+r.2.2*d.2.2) + d.2.2 * (r.2.1*s.2.2-r.2.2*s.2.1) - d.1 * (r.1*s.2.1-r.2.1*s.1) := by ring
      _ = 0 := by rw [D,A,C]; ring
  have Z : r.2.2 * dotQ s d = 0 := by
    unfold dotQ at D ⊢
    calc
      _ = s.2.2 * (r.1*d.1+r.2.1*d.2.1+r.2.2*d.2.2) - d.2.1 * (r.2.1*s.2.2-r.2.2*s.2.1) + d.1 * (r.2.2*s.1-r.1*s.2.2) := by ring
      _ = 0 := by rw [D,A,B]; ring
  exact N (extQ ((mul_eq_zero.mp X).resolve_right H)
    ((mul_eq_zero.mp Y).resolve_right H) ((mul_eq_zero.mp Z).resolve_right H))

def intersect (r s u : QRow) : Option Q3 :=
  let a := rowNorm r
  let b := rowNorm s
  let c := rowNorm u
  let h := cross a b
  let i := cross b c
  let j := cross c a
  let det := dotQ c h
  if det=0 then none else
    some ((rowRhs r*i.1+rowRhs s*j.1+rowRhs u*h.1)/det,
          (rowRhs r*i.2.1+rowRhs s*j.2.1+rowRhs u*h.2.1)/det,
          (rowRhs r*i.2.2+rowRhs s*j.2.2+rowRhs u*h.2.2)/det)

theorem intersect_of_tight (r s u : QRow) (p : Q3)
    (D : dotQ (rowNorm u) (cross (rowNorm r) (rowNorm s))≠0)
    (R : rowValue r p=rowRhs r) (S : rowValue s p=rowRhs s) (U : rowValue u p=rowRhs u) :
    intersect r s u=some p := by
  unfold intersect
  dsimp only
  rw [if_neg D]
  congr 1
  apply extQ <;> apply (div_eq_iff D).mpr <;>
    rw [← R, ← S, ← U] <;> unfold rowValue dotQ cross <;> ring

def vertices (rows : List QRow) : List Q3 :=
  (rows.flatMap fun r => rows.flatMap fun s => rows.filterMap (intersect r s)).filter (meets rows)

theorem vertex_admissible (rows : List QRow) (p : Q3) (H : p∈vertices rows) : Feas rows p :=
  (meets_exact _ _).mp (List.mem_filter.mp H).2

theorem vertex_dominates (rows : List QRow) (B : QBound rows) (p c : Q3)
    (P : Feas rows p) : ∃ q∈vertices rows,dotQ c p≤dotQ c q := by
  let d := growing c (1,0,0)
  obtain ⟨t,T,XP,r,R,Rpos,XR⟩ := line_exit rows p d P (growing_nz _ _ (by decide)) B
  let x := moveQ p d t
  have D1 : dotQ c p≤dotQ c x := by
    rw [show x=moveQ p d t from rfl,dot_move c p d t]
    exact le_add_of_nonneg_right (mul_nonneg T (growing_nonneg _ _))
  let e := growing c (tangent (rowNorm r))
  have Re : rowValue r e = 0 := grow_orth _ _ _ (tangent_zero _)
  obtain ⟨h,H,YP,s,S,Spos,YS⟩ := line_exit rows x e XP (growing_nz _ _ (tangent_nz _)) B
  let y := moveQ x e h
  have D2 : dotQ c x≤dotQ c y := by
    rw [show y=moveQ x e h from rfl,dot_move c x e h]
    exact le_add_of_nonneg_right (mul_nonneg H (growing_nonneg _ _))
  have YR : rowValue r y=rowRhs r := by
    rw [show y=moveQ x e h from rfl,row_move,Re,mul_zero,add_zero]
    exact XR
  let v := cross (rowNorm r) (rowNorm s)
  have Vnz : v ≠ (0,0,0) := cross_independent _ _ _ (nz_of_pos _ _ Rpos) Re Spos.ne'
  let f := growing c v
  have Rf : rowValue r f = 0 := grow_orth _ _ _ (cross_left _ _)
  have Sf : rowValue s f = 0 := grow_orth _ _ _ (cross_right _ _)
  obtain ⟨k,K,ZP,u,U,Upos,ZU⟩ := line_exit rows y f YP (growing_nz _ _ Vnz) B
  let z := moveQ y f k
  have D3 : dotQ c y≤dotQ c z := by
    rw [show z=moveQ y f k from rfl,dot_move c y f k]
    exact le_add_of_nonneg_right (mul_nonneg K (growing_nonneg _ _))
  have ZR : rowValue r z = rowRhs r := by
    rw [show z=moveQ y f k from rfl,row_move,Rf,mul_zero,add_zero]
    exact YR
  have ZS : rowValue s z = rowRhs s := by
    rw [show z=moveQ y f k from rfl,row_move,Sf,mul_zero,add_zero]
    exact YS
  have N : dotQ (rowNorm u) v ≠ 0 := fun W => Upos.ne' (grow_orth _ _ _ W)
  refine ⟨z,List.mem_filter.mpr ⟨?_,(meets_exact _ _).mpr ZP⟩,D1.trans (D2.trans D3)⟩
  exact List.mem_flatMap.mpr ⟨r,R,List.mem_flatMap.mpr
    ⟨s,S,List.mem_filterMap.mpr ⟨u,U,intersect_of_tight _ _ _ _ N ZR ZS ZU⟩⟩⟩

#print axioms vertex_dominates

end BurningVerified.Symbolic.Refute.Spatial
