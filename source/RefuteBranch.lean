import RefuteFixpoint

namespace BurningVerified.Symbolic.Refute

def wrapHints (hs : List Hint) (p : Proof) : Proof :=
  hs.foldr (fun h q => .cut h.uses h.divisor q) p

theorem wrapHints_checked (w : ℕ) (rs ts : List Row) (hs : List Hint)
    (R : replayHints rs hs=some ts) (p : Proof) (P : checkTree w ts p=true) :
    checkTree w rs (wrapHints hs p)=true := by
  induction hs generalizing rs with
  | nil =>
    have E : rs=ts := Option.some.inj R
    subst ts
    exact P
  | cons h hs ih =>
    unfold replayHints at R
    split at R
    · rename_i E
      have Q := ih _ R
      simpa [wrapHints,checkTree,E] using Q
    · contradiction

def branchColumn (w : ℕ) (L : Ledger) : Option ℕ :=
  (List.range w).find? (fun j => decide ((L j).lo.val < (L j).hi.val))

def pivot (L : Ledger) (j : ℕ) : ℤ := ((L j).lo.val+(L j).hi.val)/2

theorem branchColumn_some {w : ℕ} {L : Ledger} {j : ℕ}
    (S : branchColumn w L=some j) :
    j<w ∧ (L j).lo.val≤pivot L j ∧ pivot L j<(L j).hi.val := by
  have A : (L j).lo.val<(L j).hi.val := of_decide_eq_true
    (List.find?_some (p := fun i => decide ((L i).lo.val < (L i).hi.val)) S)
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some S),by unfold pivot; omega,by unfold pivot; omega⟩

theorem evolve_upper_verified (w : ℕ) (rs : List Row) (L : Ledger)
    (V : verified w rs L) (i : ℕ) (a : ℤ) :
    verified w (upperRow i a::rs) (evolve L i .upper a) := by
  let M : Move := ⟨⟨[],1,upperRow i a⟩,i,.upper,a⟩
  apply evolve_verified w rs L M V
  exact readUnit_complete [upperRow i a] i 1 0 (upperRow i a) rfl rfl

theorem evolve_lower_verified (w : ℕ) (rs : List Row) (L : Ledger)
    (V : verified w rs L) (i : ℕ) (a : ℤ) :
    verified w (lowerRow i (a+1)::rs) (evolve L i .lower (a+1)) := by
  let M : Move := ⟨⟨[],1,lowerRow i (a+1)⟩,i,.lower,a+1⟩
  apply evolve_verified w rs L M V
  exact readUnit_complete [lowerRow i (a+1)] i (-1) 0 (lowerRow i (a+1)) rfl rfl

/-- A bounded branch accelerator with saturation at every node. The
    caller can set its depth independently of the exact fallback. -/
def tryTree (w : ℕ) : ℕ → List Row → Ledger → Option Answer
  | 0,_,_ => none
  | n+1,rs,L =>
    match propagate w (mass w L+1) rs L with
    | .closed p => some (.refutation p)
    | .exhausted => none
    | .stalled ts N tr =>
      let xs := ledgerModel w N
      if Symbolic.check ⟨w,ts⟩ xs then
        some (.model xs)
      else
        match branchColumn w N with
        | none => none
        | some j =>
          let k := pivot N j
          match tryTree w n (upperRow j k::ts) (evolve N j .upper k) with
          | none => none
          | some (.model xs) => some (.model xs)
          | some (.refutation p) =>
            match tryTree w n (lowerRow j (k+1)::ts) (evolve N j .lower (k+1)) with
            | none => none
            | some (.model xs) => some (.model xs)
            | some (.refutation q) => some (.refutation (wrapHints tr (.split [(j,1)] k p q)))

theorem model_replay_weaken (w : ℕ) (rs ts : List Row) (tr : List Hint)
    (R : replayHints rs tr=some ts) (xs : List ℤ)
    (H : (Answer.model xs).valid w ts) : (Answer.model xs).valid w rs := by
  obtain ⟨L,Q⟩ := (check_iff _ _).mp H
  exact (check_iff _ _).mpr ⟨L,(replayHints_sound rs ts tr R (modelVal xs)).mpr Q⟩

theorem checked_branch (w : ℕ) (ts : List Row) (j : ℕ) (J : j < w) (k : ℤ) (p q : Proof)
    (L : checkTree w (upperRow j k::ts) p=true)
    (H : checkTree w (lowerRow j (k+1)::ts) q=true) :
    checkTree w ts (.split [(j,1)] k p q)=true := by
  have Eq : high [(j,1)] k=lowerRow j (k+1) := by simp [high,scale,lowerRow]
  simpa [checkTree,Eq,low,upperRow,J,L,H]

set_option maxHeartbeats 1000000 in
theorem tryTree_valid (w n : ℕ) (rs : List Row) (L : Ledger)
    (V : verified w rs L) (a : Answer) (H : tryTree w n rs L=some a) : a.valid w rs := by
  induction n generalizing rs L a with
  | zero => contradiction
  | succ n ih =>
    have P := propagate_valid w (mass w L+1) rs L V (Nat.lt_succ_self _)
    unfold tryTree at H
    split at H
    · rename_i p E
      rw [E] at P
      have Z : Answer.refutation p=a := Option.some.inj H
      subst a
      exact P
    · contradiction
    · rename_i ts N tr E
      rw [E] at P
      obtain ⟨R,Ok,_,_,_⟩ := P
      dsimp only at H
      split at H
      · rename_i C
        have Y : Answer.model (ledgerModel w N)=a := Option.some.inj H
        subst a
        exact model_replay_weaken w rs ts tr R _ C
      · split at H
        · contradiction
        · rename_i j T
          have J := (branchColumn_some T).1
          split at H
          · contradiction
          · rename_i xs X
            have O := ih _ _ (evolve_upper_verified w ts N Ok j (pivot N j)) _ X
            have Z : Answer.model xs=a := Option.some.inj H
            subst a
            exact model_replay_weaken w rs ts tr R xs (model_cons_weaken _ _ _ _ O)
          · rename_i p X
            have O := ih _ _ (evolve_upper_verified w ts N Ok j (pivot N j)) _ X
            split at H
            · contradiction
            · rename_i xs Y
              have S := ih _ _ (evolve_lower_verified w ts N Ok j (pivot N j)) _ Y
              have Z : Answer.model xs=a := Option.some.inj H
              subst a
              exact model_replay_weaken w rs ts tr R xs (model_cons_weaken _ _ _ _ S)
            · rename_i q Y
              have Q := ih _ _ (evolve_lower_verified w ts N Ok j (pivot N j)) _ Y
              have Z : Answer.refutation (wrapHints tr (.split [(j,1)] (pivot N j) p q))=a :=
                Option.some.inj H
              subst a
              exact wrapHints_checked _ _ _ _ R _ (checked_branch _ _ _ J _ _ _ O Q)

def solveBoxBranch (A : Numbered) (B : ℕ → ℕ) : Answer :=
  let rs := (addBox A B).rows
  let L := seededLedger A B
  match tryTree A.width (mass A.width L+1) rs L with
  | some a => a
  | none => solveBox A B

theorem solveBoxBranch_valid (A : Numbered) (B : ℕ → ℕ) (W : wellScoped A.width A.rows) :
    (solveBoxBranch A B).valid A.width (addBox A B).rows := by
  unfold solveBoxBranch
  dsimp only
  split
  · rename_i a E
    exact tryTree_valid _ _ _ _ (seeded_verified A B) _ E
  · exact solveBox_valid A B W

#print axioms wrapHints_checked
#print axioms tryTree_valid
#print axioms solveBoxBranch_valid
end BurningVerified.Symbolic.Refute
