import RefuteBranch

namespace BurningVerified.Symbolic.Refute

def termsScoped (w : ℕ) (ts : Terms) : Prop := ∀ t∈ts,t.1<w

theorem termsScoped_scale (w : ℕ) (ts : Terms) (k : ℤ)
    (W : termsScoped w ts) : termsScoped w (scale k ts) := by
  intro t T
  obtain ⟨y,Y,rfl⟩ := List.mem_map.mp T
  exact W y Y

theorem combine_scoped (w : ℕ) (rs : List Row) (us : List Use) (r : Row)
    (W : wellScoped w rs) (E : combine rs us=some r) : termsScoped w r.terms := by
  induction us generalizing r with
  | nil =>
    cases E
    intro t T
    contradiction
  | cons x xs ih =>
    obtain ⟨j,k⟩ := x
    unfold combine at E
    split at E
    · rename_i p q P Q
      injection E with Eq
      subst r
      intro t T
      rcases List.mem_append.mp T with R|R
      · exact termsScoped_scale _ _ _ (W _ (List.mem_of_getElem? P)) t R
      · exact ih q Q t R
    · contradiction

theorem round_scoped (w : ℕ) (r q : Row) (k : ℕ)
    (W : termsScoped w r.terms) (E : roundRow k r=some q) : termsScoped w q.terms := by
  unfold roundRow at E
  dsimp only at E
  split at E
  · injection E with Eq
    subst q
    intro t T
    obtain ⟨x,X,rfl⟩ := List.mem_map.mp T
    obtain ⟨z,Z,J⟩ := List.mem_map.mp
      (normKeys_sub r.terms x.1 (List.mem_map.mpr ⟨x,X,rfl⟩))
    exact J ▸ W z Z
  · contradiction

theorem replayHints_scoped (w : ℕ) (rs ts : List Row) (hs : List Hint)
    (W : wellScoped w rs) (R : replayHints rs hs=some ts) : wellScoped w ts := by
  induction hs generalizing rs with
  | nil =>
    have Eq : rs=ts := Option.some.inj R
    exact Eq ▸ W
  | cons h hs ih =>
    unfold replayHints at R
    split at R
    · rename_i E
      apply ih _ (scoped_cons W _ ?_) R
      cases C : combine rs h.uses with
      | none => simp [C] at E
      | some q => exact round_scoped _ _ _ _ (combine_scoped _ _ _ _ W C) (by simpa [C] using E)
    · contradiction

theorem propagate_stalled_mass (w fuel : ℕ) (rs ts : List Row) (L N : Ledger) (trace : List Hint)
    (R : propagate w fuel rs L=.stalled ts N trace) : mass w N≤mass w L := by
  induction fuel generalizing rs L trace with
  | zero => contradiction
  | succ n ih =>
    unfold propagate at R
    split at R
    · contradiction
    · rename_i E
      have C := findConflict_none E
      split at R
      · contradiction
      · split at R
        · cases R
          exact le_rfl
        · rename_i m M
          obtain ⟨J,S,_,_⟩ := chooseMove_good _ _ _ _ M
          split at R
          · contradiction
          · rename_i ts' L' hs Q
            cases R
            exact (ih _ _ _ Q).trans (evolve_mass_lt w L m J S C).le
          · contradiction

theorem ledgerModel_entry (w : ℕ) (L : Ledger) (j : ℕ) (J : j<w) :
    modelVal (ledgerModel w L) j=(L j).lo.val := by
  simp [modelVal,ledgerModel,List.getElem?_map,List.getElem?_range J]

theorem branchColumn_none (w : ℕ) (L : Ledger) (C : consistent w L) (N : branchColumn w L=none) :
    ∀ j < w, (L j).lo.val=(L j).hi.val := by
  intro j J
  have U := List.find?_eq_none.mp N j (List.mem_range.mpr J)
  have T : (L j).hi.val≤(L j).lo.val := by simpa using U
  exact le_antisymm (C j J) T

theorem fixedLedger_model (w : ℕ) (rs : List Row) (L : Ledger)
    (W : wellScoped w rs) (V : verified w rs L) (C : consistent w L)
    (F : chooseClose w rs L=none) (N : branchColumn w L=none) :
    Symbolic.check ⟨w,rs⟩ (ledgerModel w L)=true := by
  apply (check_iff _ _).mpr
  refine ⟨by simp [ledgerModel],?_⟩
  intro r R
  obtain ⟨i,I⟩ := List.mem_iff_getElem?.mp R
  have K (t : Term ℕ) (T : t∈compactTerms r.terms) : t.1<w := by
    obtain ⟨u,U,Eq⟩ := List.mem_map.mp (compactKeys_sub _ _ (List.mem_map.mpr ⟨t,T,rfl⟩))
    exact Eq ▸ W r R u U
  have B := close_fixpoint w rs L i r I K V F
  change dot (modelVal (ledgerModel w L)) r.terms≤r.rhs
  rw [← dot_compact (modelVal (ledgerModel w L)) r.terms]
  have D : dot (modelVal (ledgerModel w L)) (compactTerms r.terms) = minAct L (compactTerms r.terms) := by
    unfold dot minAct
    congr 1
    apply List.map_congr_left
    intro t T
    change t.2 * modelVal (ledgerModel w L) t.1 = minTerm L t
    rw [ledgerModel_entry _ _ _ (K t T)]
    unfold minTerm
    rw [← branchColumn_none w L C N t.1 (K t T)]
    simp
  rwa [D]

set_option maxHeartbeats 1000000 in
theorem tryTree_exists (w fuel : ℕ) (rs : List Row) (L : Ledger)
    (W : wellScoped w rs) (V : verified w rs L) (F : mass w L<fuel) :
    ∃ a, tryTree w fuel rs L=some a := by
  induction fuel generalizing rs L with
  | zero => omega
  | succ n ih =>
    have valid := propagate_valid w (mass w L+1) rs L V (Nat.lt_succ_self _)
    unfold tryTree
    split
    · exact ⟨_,rfl⟩
    · rename_i E
      rw [E] at valid
      exact valid.elim
    · rename_i ts N tr E
      have B := propagate_stalled_mass w (mass w L+1) rs ts L N tr E
      rw [E] at valid
      obtain ⟨R,V',C,Close,_⟩ := valid
      have W' := replayHints_scoped w rs ts tr W R
      dsimp only
      split
      · exact ⟨_,rfl⟩
      · rename_i NC
        split
        · rename_i NB
          exact (NC (fixedLedger_model w ts N W' V' C Close NB)).elim
        · rename_i j J
          obtain ⟨S,M1,M2⟩ := branchColumn_some J
          let k := pivot N j
          let a : Move := ⟨⟨[],1,upperRow j k⟩,j,.upper,k⟩
          let b : Move := ⟨⟨[],1,lowerRow j (k+1)⟩,j,.lower,k+1⟩
          have Ka : mass w (evolve N j .upper k)<n :=
            (evolve_mass_lt w N a S M2 C).trans_le (B.trans (by omega))
          have Kb : mass w (evolve N j .lower (k+1))<n :=
            (evolve_mass_lt w N b S (show (N j).lo.val<k+1 by omega) C).trans_le (B.trans (by omega))
          obtain ⟨p,P⟩ := ih (upperRow j k::ts) (evolve N j .upper k)
            (scoped_cons W' _ (by simp [upperRow,S])) (evolve_upper_verified _ _ _ V' _ _) Ka
          cases p with
          | model xs => exact ⟨.model xs,by simpa [k,P]⟩
          | refutation p =>
            obtain ⟨q,Q⟩ := ih (lowerRow j (k+1)::ts) (evolve N j .lower (k+1))
              (scoped_cons W' _ (by simp [lowerRow,S])) (evolve_lower_verified _ _ _ V' _ _) Kb
            cases q with
            | model xs => exact ⟨.model xs,by simpa [k,P,Q]⟩
            | refutation q =>
              exact ⟨.refutation (wrapHints tr (.split [(j,1)] k p q)),by simpa [k,P,Q]⟩

theorem solveBoxBranch_finishes (A : Numbered) (B : ℕ → ℕ) (W : wellScoped A.width A.rows) :
    ∃ a, tryTree A.width (mass A.width (seededLedger A B)+1) (addBox A B).rows (seededLedger A B)
      = some a :=
  tryTree_exists _ _ _ _ (scoped_addBox A B W) (seeded_verified A B) (Nat.lt_succ_self _)

#print axioms replayHints_scoped
#print axioms fixedLedger_model
#print axioms solveBoxBranch_finishes
end BurningVerified.Symbolic.Refute
