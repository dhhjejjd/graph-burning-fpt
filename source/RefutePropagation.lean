import RefuteBox

namespace BurningVerified.Symbolic.Refute

abbrev Terms := List (Term ℕ)

def stripZero (ts : Terms) : Terms :=
  ts.filter (fun t => decide (t.2 ≠ 0))

def compactTerms (ts : Terms) : Terms := stripZero (normalize ts)

theorem dot_stripZero (v : ℕ → ℤ) (ts : Terms) : dot v (stripZero ts) = dot v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases T : t.2=0
    · simp [stripZero,T,dot] at ih ⊢
      exact ih
    · simp only [stripZero,List.filter_cons,decide_eq_true T,if_true]
      change t.2*v t.1+dot v (stripZero ts) = t.2*v t.1+dot v ts
      rw [ih]

theorem dot_compact (v : ℕ → ℤ) (ts : Terms) : dot v (compactTerms ts) = dot v ts := by
  rw [compactTerms,dot_stripZero,dot_normalize]

def basis (j : ℕ) (i : ℕ) : ℤ := if i=j then 1 else 0

def keepOut (j : ℕ) (ts : Terms) : Terms := ts.filter (fun t => decide (t.1 ≠ j))

theorem dot_split (v : ℕ → ℤ) (j : ℕ) (ts : Terms) :
    dot v ts = dot (basis j) ts * v j + dot v (keepOut j ts) := by
  induction ts with
  | nil => simp [dot,keepOut]
  | cons t ts ih =>
    by_cases E : t.1=j
    · have H : keepOut j (t::ts)=keepOut j ts := by simp [keepOut,E]
      rw [H]
      change t.2*v t.1+dot v ts = (t.2*basis j t.1+dot (basis j) ts)*v j+_
      rw [ih,E]
      simp [basis]
      ring
    · have H : keepOut j (t::ts)=t::keepOut j ts := by simp [keepOut,E]
      rw [H]
      change t.2*v t.1+dot v ts =
        (t.2*basis j t.1+dot (basis j) ts)*v j+(t.2*v t.1+dot v (keepOut j ts))
      rw [ih]
      simp [basis,E]
      ring

theorem keys_addCoeff (t : Term ℕ) (ts : Terms) (j : ℕ) :
    j ∈ (addCoeff t ts).map Prod.fst ↔ j=t.1 ∨ j ∈ ts.map Prod.fst := by
  induction ts with
  | nil => simp [addCoeff]
  | cons s ss ih =>
    by_cases E : t.1=s.1
    · simp [addCoeff,E]
    · simp only [addCoeff,if_neg E,List.map_cons,List.mem_cons,ih]
      tauto

theorem keys_addCoeff_nodup (t : Term ℕ) (ts : Terms)
    (H : (ts.map Prod.fst).Nodup) : ((addCoeff t ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [addCoeff]
  | cons s ss ih =>
    by_cases E : t.1=s.1
    · simpa [addCoeff,E] using H
    · simp only [addCoeff,if_neg E,List.map_cons,List.nodup_cons] at H ⊢
      exact ⟨fun J => ((keys_addCoeff t ss s.1).mp J).elim (fun K => E K.symm) H.1,ih H.2⟩

theorem keys_normal_nodup (ts : Terms) : ((normalize ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [normalize]
  | cons t ts ih => exact keys_addCoeff_nodup t _ ih

theorem keys_strip_sub (ts : Terms) : List.Sublist ((stripZero ts).map Prod.fst) (ts.map Prod.fst) :=
  List.filter_sublist.map _

theorem keys_compact_nodup (ts : Terms) : ((compactTerms ts).map Prod.fst).Nodup :=
  (keys_normal_nodup ts).sublist (keys_strip_sub _)

theorem absent_basis (j : ℕ) (ts : Terms) (H : j ∉ ts.map Prod.fst) : dot (basis j) ts=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at H
    change t.2*basis j t.1+dot (basis j) ts=0
    rw [ih H.2]
    simp [basis,Ne.symm H.1]

theorem present_basis (ts : Terms) (H : (ts.map Prod.fst).Nodup)
    (t : Term ℕ) (T : t∈ts) : dot (basis t.1) ts=t.2 := by
  induction ts with
  | nil => contradiction
  | cons s ss ih =>
    simp only [List.map_cons,List.nodup_cons] at H
    rcases List.mem_cons.mp T with rfl|M
    · change t.2*basis t.1 t.1+dot (basis t.1) ss=t.2
      simp [basis,absent_basis _ _ H.1]
    · have N : s.1≠t.1 := fun E => H.1 (E ▸ List.mem_map.mpr ⟨t,M,rfl⟩)
      change s.2*basis t.1 s.1+dot (basis t.1) ss=t.2
      simp [basis,N,ih H.2 M]

theorem compact_mono (ts : Terms) (j : ℕ) (a : ℤ) (A : a≠0)
    (H : ∀ v : ℕ → ℤ, dot v ts = a * v j) : compactTerms ts = [(j,a)] := by
  let ys := compactTerms ts
  have N : (ys.map Prod.fst).Nodup := keys_compact_nodup _
  have E (v) : dot v ys=a*v j := (dot_compact v _).trans (H v)
  have Y (t : Term ℕ) (T : t∈ys) : t=(j,a) := by
    have K := (present_basis ys N t T).symm.trans (E (basis t.1))
    have Z : t.2≠0 := by
      change t ∈ stripZero (normalize ts) at T
      exact of_decide_eq_true (List.mem_filter.mp T).2
    have J : j=t.1 := by
      by_contra F
      exact Z (by simpa [basis,F] using K)
    exact Prod.ext J.symm (by simpa [basis,J] using K)
  cases R : ys with
  | nil =>
    have V := E (basis j)
    rw [R] at V
    exact (A (by simpa [basis,dot] using V.symm)).elim
  | cons y zs =>
    have J := Y y (by rw [R]; simp)
    subst y
    have Z : zs=[] := by
      cases zs with
      | nil => rfl
      | cons z zz =>
        have K := Y z (by rw [R]; simp)
        subst z
        rw [R] at N
        simp at N
    exact (R.trans (by rw [Z]))

/-- Optional indices for checked (lower, upper) rows, not trusted numbers. -/
abbrev Guide := ℕ → Option (ℕ × ℕ)

def readUnit (rs : List Row) (j : ℕ) (a : ℤ) (i : ℕ) : Option ℤ := do
  let r ← rs[i]?
  if compactTerms r.terms = [(j,a)] then some r.rhs else none

theorem readUnit_spec (rs : List Row) (j : ℕ) (a : ℤ) (i : ℕ) (b : ℤ)
    (R : readUnit rs j a i=some b) :
    ∃ r, rs[i]?=some r ∧ r.rhs=b ∧ ∀ v, dot v r.terms=a*v j := by
  unfold readUnit at R
  cases E : rs[i]? with
  | none => simp [E] at R
  | some r =>
    by_cases C : compactTerms r.terms=[(j,a)]
    · have S : r.rhs=b := by simpa [E,C] using R
      refine ⟨r,rfl,S,fun v => ?_⟩
      rw [← dot_compact v r.terms,C]
      simp [dot]
    · simp [E,C] at R

theorem readUnit_complete (rs : List Row) (j : ℕ) (a : ℤ) (i : ℕ) (r : Row)
    (R : rs[i]?=some r) (D : compactTerms r.terms=[(j,a)]) :
    readUnit rs j a i=some r.rhs := by simp [readUnit,R,D]

def cancelling (rs : List Row) (guide : Guide) : Terms → Option (List Use × ℤ)
  | [] => some ([],0)
  | (j,a)::ts => do
    let (uses,b) ← cancelling rs guide ts
    if a=0 then some (uses,b)
    else
      let (lo,hi) ← guide j
      let lower := 0<a
      let i := if lower then lo else hi
      let rhs ← readUnit rs j (if lower then -1 else 1) i
      some ((i,a.natAbs)::uses,(a.natAbs:ℤ)*rhs+b)

theorem cancelling_spec (rs : List Row) (guide : Guide) (ts : Terms)
    (uses : List Use) (b : ℤ) (H : cancelling rs guide ts=some (uses,b)) :
    ∃ r, combine rs uses=some r ∧ r.rhs=b ∧ ∀ v, dot v r.terms= -dot v ts := by
  induction ts generalizing uses b with
  | nil =>
    have E : ([],(0:ℤ))=(uses,b) := Option.some.inj H
    cases E
    exact ⟨⟨[],0⟩,rfl,rfl,by intro v; simp [dot]⟩
  | cons z ts ih =>
    obtain ⟨j,a⟩ := z
    cases T : cancelling rs guide ts with
    | none => simp [cancelling,T] at H
    | some data =>
      obtain ⟨us,c⟩ := data
      obtain ⟨r,X,Y,Z⟩ := ih us c T
      by_cases Za : a=0
      · subst a
        have E : (us,c)=(uses,b) := by simpa [cancelling,T] using H
        cases E
        refine ⟨r,X,Y,?_⟩
        intro v
        rw [Z]
        simp [dot]
      · cases G : guide j with
        | none => simp [cancelling,T,Za,G] at H
        | some pair =>
          obtain ⟨l,u⟩ := pair
          let i := if 0<a then l else u
          let s := if 0<a then (-1:ℤ) else 1
          cases F : readUnit rs j s i with
          | none => simp [cancelling,T,Za,G,F,i,s] at H
          | some d =>
            have J : ((i,a.natAbs)::us,(a.natAbs:ℤ)*d+c)=(uses,b) := by
              simpa [cancelling,T,Za,G,F,i,s] using H
            cases J
            obtain ⟨src,E,D,V⟩ := readUnit_spec rs j s i d F
            refine ⟨plusScaled a.natAbs src r,by simp [combine,E,X],by simp [plusScaled,D,Y],?_⟩
            intro v
            change dot v (scale a.natAbs src.terms ++ r.terms) = -(a*v j + dot v ts)
            rw [dot_append,dot_scale,V,Z]
            have N : (a.natAbs:ℤ)*s = -a := by
              by_cases P : 0<a
              · simp [s,P,Int.natAbs_of_nonneg (le_of_lt P)]
              · simp [s,P,Int.ofNat_natAbs_of_nonpos (le_of_not_gt P)]
            rw [← mul_assoc,N]
            ring

structure Hint where
  uses : List Use
  divisor : ℕ
  newRow : Row

def propose (rs : List Row) (guide : Guide) (row j : ℕ) : Option Hint := do
  let r ← rs[row]?
  let ts := compactTerms r.terms
  let a := dot (basis j) ts
  let (uses,_) ← cancelling rs guide (keepOut j ts)
  let k := a.natAbs
  let u := (row,1)::uses
  let combined ← combine rs u
  let q ← roundRow k combined
  some ⟨u,k,q⟩

theorem propose_replays (rs : List Row) (guide : Guide) (row j : ℕ) (h : Hint)
    (P : propose rs guide row j=some h) :
    (combine rs h.uses).bind (roundRow h.divisor)=some h.newRow := by
  unfold propose at P
  cases E : rs[row]? with
  | none => simp [E] at P
  | some r =>
    cases T : cancelling rs guide (keepOut j (compactTerms r.terms)) with
    | none => simp [E,T] at P
    | some data =>
      obtain ⟨us,b⟩ := data
      cases F : combine rs ((row,1)::us) with
      | none => simp [E,T,F] at P
      | some m =>
        cases R : roundRow (dot (basis j) (compactTerms r.terms)).natAbs m with
        | none => simp [E,T,F,R] at P
        | some q =>
          have Z : ⟨(row,1)::us,(dot (basis j) (compactTerms r.terms)).natAbs,q⟩=h := by
            simpa [E,T,F,R] using P
          subst h
          simp [F,R]

theorem hint_holds (rs : List Row) (h : Hint)
    (R : (combine rs h.uses).bind (roundRow h.divisor)=some h.newRow)
    (v : ℕ → ℤ) (H : ∀ r∈rs,r.holds v) : h.newRow.holds v := by
  cases E : combine rs h.uses with
  | none => simp [E] at R
  | some r =>
    exact roundRow_sound h.divisor r _ (by simpa [E] using R) v (combine_sound rs h.uses r E v H)

#print axioms compact_mono
#print axioms cancelling_spec
#print axioms propose_replays
end BurningVerified.Symbolic.Refute
