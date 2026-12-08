import RefutePresolve

namespace BurningVerified.Symbolic.Refute

def minTerm (L : Ledger) (t : Term ℕ) : ℤ :=
  t.2 * (if 0<t.2 then (L t.1).lo.val else (L t.1).hi.val)

def minAct (L : Ledger) (ts : Terms) : ℤ := (ts.map (minTerm L)).sum

theorem normKeys_sub (ts : Terms) (j : ℕ) (N : j∈(normalize ts).map Prod.fst) :
    j∈ts.map Prod.fst := by
  induction ts with
  | nil => exact N
  | cons t ts ih =>
    rcases (keys_addCoeff t (normalize ts) j).mp N with J|J
    · simp [J]
    · exact List.mem_cons_of_mem _ (ih J)

theorem compactKeys_sub (ts : Terms) (j : ℕ) (M : j∈(compactTerms ts).map Prod.fst) :
    j∈ts.map Prod.fst := normKeys_sub ts j ((keys_strip_sub (normalize ts)).subset M)

theorem cancelling_ledger (w : ℕ) (rs : List Row) (L : Ledger) (ts : Terms)
    (V : verified w rs L) (W : ∀ t∈ts,t.1<w) :
    ∃ uses, cancelling rs (toGuide w L) ts=some (uses,-minAct L ts) := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons z ts ih =>
    obtain ⟨j,a⟩ := z
    obtain ⟨us,I⟩ := ih (fun t T => W t (List.mem_cons_of_mem _ T))
    have jW : j<w := W (j,a) (by simp)
    obtain ⟨Bl,Bu⟩ := V j jW
    by_cases Z : a=0
    · subst a
      exact ⟨us,by simp [cancelling,I,minAct,minTerm]⟩
    · by_cases S : 0<a
      · refine ⟨((L j).lo.idx,a.natAbs)::us,?_⟩
        simp [cancelling,I,Z,toGuide,jW,S,Bl,minAct,minTerm,
          Int.natAbs_of_nonneg (le_of_lt S)]
        ring
      · refine ⟨((L j).hi.idx,a.natAbs)::us,?_⟩
        simp [cancelling,I,Z,toGuide,jW,S,Bu,minAct,minTerm,
          Int.ofNat_natAbs_of_nonpos (le_of_not_gt S)]
        ring

theorem close_fixpoint (w : ℕ) (rs : List Row) (L : Ledger) (i : ℕ) (r : Row)
    (E : rs[i]?=some r) (W : ∀ t∈compactTerms r.terms,t.1<w)
    (V : verified w rs L) (F : chooseClose w rs L=none) :
    minAct L (compactTerms r.terms) ≤ r.rhs := by
  have I := List.getElem?_eq_some_iff.mp E
  have J : i<rs.length := I.1
  have N := List.findSome?_eq_none_iff.mp F i (List.mem_range.mpr J)
  obtain ⟨us,U⟩ := cancelling_ledger w rs L _ V W
  by_contra! B
  have X : r.rhs+(-minAct L (compactTerms r.terms))<0 := by omega
  simp [proposeClose,E,U,X] at N

def wouldBound (L : Ledger) (r : Row) (t : Term ℕ) : ℤ :=
  (r.rhs-minAct L (keepOut t.1 (compactTerms r.terms)))/(t.2.natAbs:ℤ)

theorem move_search_none (w : ℕ) (rs : List Row) (L : Ledger) (i : ℕ) (r : Row)
    (R : rs[i]?=some r) (t : Term ℕ) (T : t∈compactTerms r.terms)
    (F : chooseMove w rs L=none) : onCandidate w rs L i t.1=none := by
  have I : i<rs.length := (List.getElem?_eq_some_iff.mp R).1
  have N := List.findSome?_eq_none_iff.mp F i (List.mem_range.mpr I)
  rw [R] at N
  exact List.findSome?_eq_none_iff.mp N t T

theorem bounds_fixpoint (w : ℕ) (rs : List Row) (L : Ledger) (i : ℕ) (r : Row)
    (R : rs[i]?=some r) (t : Term ℕ) (T : t∈compactTerms r.terms)
    (W : ∀ x∈compactTerms r.terms,x.1<w) (V : verified w rs L)
    (F : chooseMove w rs L=none) :
    if 0<t.2 then (L t.1).hi.val ≤ wouldBound L r t
    else -wouldBound L r t ≤ (L t.1).lo.val := by
  have NZ : t.2≠0 := of_decide_eq_true (List.mem_filter.mp T).2
  have P := present_basis _ (keys_compact_nodup _) t T
  obtain ⟨us,U⟩ := cancelling_ledger w rs L (keepOut t.1 (compactTerms r.terms)) V
    (fun x X => W x (List.mem_filter.mp X).1)
  obtain ⟨h,E,_,_,B,H⟩ := propose_exact rs (toGuide w L) i t.1 r R t.2 P.symm NZ _ _ U
  have N := move_search_none w rs L i r R t T F
  have J := W t T
  by_cases S : 0<t.2
  · have A : readUnit [h.newRow] t.1 1 0=some h.newRow.rhs :=
      readUnit_complete _ _ _ _ _ rfl (by simpa [unitSign,S] using H)
    have Eq : h.newRow.rhs = wouldBound L r t := by
      simpa [wouldBound,sub_eq_add_neg] using B
    rw [if_pos S]
    by_contra! Z
    have K : h.newRow.rhs < (L t.1).hi.val := by rwa [Eq]
    simp [onCandidate,E,A,J,K] at N
  · have A : readUnit [h.newRow] t.1 (-1) 0=some h.newRow.rhs :=
      readUnit_complete _ _ _ _ _ rfl (by simpa [unitSign,S] using H)
    have D : readUnit [h.newRow] t.1 1 0=none := by
      simp [readUnit,H,unitSign,S]
    have Eq : h.newRow.rhs = wouldBound L r t := by
      simpa [wouldBound,sub_eq_add_neg] using B
    rw [if_neg S]
    by_contra! Z
    have K : (L t.1).lo.val < -h.newRow.rhs := by rwa [Eq]
    simp [onCandidate,E,A,D,J,K] at N

theorem stalled_original_bounds (A : Numbered) (B : ℕ → ℕ)
    (W : wellScoped A.width A.rows) (rs : List Row) (L : Ledger) (hs : List Hint)
    (E : sweepBox A B=.stalled rs L hs) :
    ∀ r∈A.rows,
      minAct L (compactTerms r.terms) ≤ r.rhs ∧
      ∀ t∈compactTerms r.terms,
        if 0<t.2 then (L t.1).hi.val ≤ wouldBound L r t
        else -wouldBound L r t ≤ (L t.1).lo.val := by
  have V := sweepBox_valid A B
  rw [E] at V
  obtain ⟨R,H,_,F,M⟩ := V
  have incl : (addBox A B).rows ⊆ rs := by
    clear E H F M
    let src := (addBox A B).rows
    change replayHints src hs=some rs at R
    have go : ∀ (ks : List Hint) (xs : List Row), replayHints xs ks=some rs → xs ⊆ rs := by
      intro ks
      induction ks with
      | nil =>
        intro xs X
        cases X
        exact List.Subset.refl _
      | cons h ks ih =>
        intro xs X
        unfold replayHints at X
        split at X
        · exact fun a A => ih _ X (List.mem_cons_of_mem _ A)
        · contradiction
    exact go hs src R
  intro r Rr
  have RM : r∈rs := incl (List.mem_append_left _ Rr)
  obtain ⟨i,I⟩ := List.mem_iff_getElem?.mp RM
  have Scope (t : Term ℕ) (T : t∈compactTerms r.terms) : t.1 < A.width := by
    obtain ⟨u,U,Q⟩ := List.mem_map.mp (compactKeys_sub _ _ (List.mem_map.mpr ⟨t,T,rfl⟩))
    rw [← Q]
    exact W r Rr u U
  exact ⟨close_fixpoint _ _ _ _ _ I Scope H F,fun t T => bounds_fixpoint _ _ _ _ _ I t T Scope H M⟩

#print axioms close_fixpoint
#print axioms bounds_fixpoint
#print axioms stalled_original_bounds
end BurningVerified.Symbolic.Refute
