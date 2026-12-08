import BatchRuns

namespace BurningOrdinary.Batch

def advance (n h : ℕ) : ℕ := min n h

theorem advance_add (n x y : ℕ) :
    advance n (x+y)=advance n x+advance (n-advance n x) y := by
  unfold advance
  omega

def centerList (q : ℕ) : List ℕ → ℕ → ℕ → Option ℕ
  | [],_,_ => none
  | r::rs,s,n =>
    let w := min n (odd r)
    if q=r then some (s+w/2) else centerList q rs (s+w) (n-w)

theorem centerList_none (q : ℕ) (xs : List ℕ) (s n : ℕ) :
    centerList q xs s n=none ↔ q∉xs := by
  induction xs generalizing s n with
  | nil => simp [centerList]
  | cons a as ih => by_cases H : q=a <;> simp [centerList,H,ih]

theorem centerList_append (q : ℕ) (xs ys : List ℕ) (s n : ℕ) :
    centerList q (xs++ys) s n =
      (centerList q xs s n).orElse (fun () =>
        let used := advance n (mass odd xs)
        centerList q ys (s+used) (n-used)) := by
  induction xs generalizing s n with
  | nil => simp [centerList,advance]
  | cons a as ih =>
    by_cases H : q=a
    · simp [centerList,H]
    · simp only [List.cons_append,centerList,if_neg H,mass_cons,ih,advance_add]
      have A : advance n (odd a)=min n (odd a) := rfl
      rw [A]
      simp only [Nat.add_assoc,Nat.sub_sub]

/-- Cost of the radii strictly above q within the run. -/
def aboveMass (r : Run) (q : ℕ) : ℕ :=
  r.hi^2-(q+1)^2

def centerRun (q : ℕ) (r : Run) (s n : ℕ) : Option ℕ :=
  if hit q r then
    let u := advance n (aboveMass r q)
    let w := min (n-u) (odd q)
    some (s+u+w/2)
  else none

theorem centerRun_exact (q : ℕ) (r : Run) (s n : ℕ) :
    centerRun q r s n = centerList q r.expand s n := by
  by_cases X : hit q r
  · obtain ⟨a,h⟩ := r
    have A : a≤q := X.1
    have B : q+1≤h := X.2
    have C : a≤q+1 := by omega
    rw [expand_split a (q+1) h C B,expand_split a q (q+1) A (by omega)]
    have O : (Run.mk q (q+1)).expand=[q] := by simp [Run.expand,descending]
    rw [O,centerList_append]
    have No : centerList q (Run.mk (q+1) h).expand s n=none := by
      apply (centerList_none _ _ _ _).mpr
      intro J
      have K := (expand_mem _ _).mp J
      change q+1≤q ∧ q<h at K
      omega
    rw [No,expand_mass]
    simp [centerRun,X,centerList,aboveMass,squareMass]
  · have N : centerList q r.expand s n=none := (centerList_none _ _ _ _).mpr
      (fun J => X ((expand_mem _ _).mp J))
    simp [centerRun,X,N]

def centerRuns (q : ℕ) : List Run → ℕ → ℕ → Option ℕ
  | [],_,_ => none
  | r::rs,s,n =>
    match centerRun q r s n with
    | some y => some y
    | none =>
      let u := advance n (squareMass r)
      centerRuns q rs (s+u) (n-u)

theorem centerRuns_exact (q : ℕ) (rs : List Run) (s n : ℕ) :
    centerRuns q rs s n = centerList q (expandRuns rs) s n := by
  induction rs generalizing s n with
  | nil => rfl
  | cons r rs ih =>
    change _=centerList q (r.expand++expandRuns rs) s n
    rw [centerRuns,centerList_append,← centerRun_exact,expand_mass]
    cases E : centerRun q r s n <;> simp [E,ih]

def windowLo (r : Run) (q : ℕ) : ℕ := aboveMass r q
def windowHi (r : Run) (q : ℕ) : ℕ := r.hi^2-q^2

/-- Arithmetic random access to a covering radius, before clipping the tail. -/
def pointRadius (r : Run) (x : ℕ) : ℕ :=
  ceilRoot (r.hi^2-x)-1

theorem pointRadius_exact (r : Run) (x : ℕ) (X : x<squareMass r) :
    hit (pointRadius r x) r ∧ windowLo r (pointRadius r x)≤x ∧ x<windowHi r (pointRadius r x) := by
  let z := r.hi^2-x
  let t := ceilRoot z
  have Z : r.lo^2<z := by unfold squareMass at X; dsimp [z]; omega
  have L : r.lo<t := by
    by_contra! E
    have T := (ceilRoot_iff z r.lo).mp E
    omega
  have R : t≤r.hi := (ceilRoot_iff z r.hi).mpr (by dsimp [z]; omega)
  have P : t-1+1=t := by omega
  have S : z≤t^2 := (ceilRoot_iff z t).mp le_rfl
  have V : (t-1)^2<z := by
    by_contra! E
    have T := (ceilRoot_iff z (t-1)).mpr E
    omega
  change hit (t-1) r ∧ r.hi^2-(t-1+1)^2≤x ∧ x<r.hi^2-(t-1)^2
  rw [P]
  unfold hit
  dsimp [z] at *
  omega

theorem window_unique (r : Run) (x q : ℕ) (H : hit q r)
    (A : windowLo r q≤x) (B : x<windowHi r q) : pointRadius r x=q := by
  have Z : r.hi^2-x≤(q+1)^2 := by unfold windowLo aboveMass at A; omega
  have P : q^2<r.hi^2-x := by unfold windowHi at B; omega
  have T := (ceilRoot_iff (r.hi^2-x) (q+1)).mpr Z
  have U : q<ceilRoot (r.hi^2-x) := by
    by_contra! K
    have V := (ceilRoot_iff (r.hi^2-x) q).mp K
    omega
  unfold pointRadius
  omega

def pointRadiusRuns (x : ℕ) : List Run → Option ℕ
  | [] => none
  | r::rs =>
    if x<squareMass r then some (pointRadius r x)
    else pointRadiusRuns (x-squareMass r) rs

theorem pointRadiusRuns_some (x : ℕ) (rs : List Run)
    (X : x<(rs.map squareMass).sum) :
    ∃ q∈expandRuns rs, pointRadiusRuns x rs=some q := by
  induction rs generalizing x with
  | nil => simp at X
  | cons r rs ih =>
    by_cases H : x<squareMass r
    · have M := (pointRadius_exact r x H).1
      exact ⟨_,List.mem_flatMap.mpr ⟨r,by simp,(expand_mem _ _).mpr M⟩,by simp [pointRadiusRuns,H]⟩
    · simp only [List.map_cons,List.sum_cons] at X
      obtain ⟨q,Q,E⟩ := ih (x-squareMass r) (by omega)
      exact ⟨q,List.mem_append_right _ Q,by simp [pointRadiusRuns,H,E]⟩

#print axioms centerRuns_exact
#print axioms pointRadius_exact
#print axioms window_unique
end BurningOrdinary.Batch
