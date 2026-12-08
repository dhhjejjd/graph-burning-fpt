import RefuteOutput

namespace BurningVerified.Symbolic.Refute

theorem propagate_trace_mass (w fuel : ℕ) (rs ts : List Row) (L N : Ledger)
    (hs : List Hint) (E : propagate w fuel rs L=.stalled ts N hs) :
    hs.length+mass w N≤mass w L := by
  induction fuel generalizing rs L hs with
  | zero => contradiction
  | succ n ih =>
    unfold propagate at E
    split at E
    · contradiction
    · rename_i C
      have Q := findConflict_none C
      split at E
      · contradiction
      · split at E
        · cases E
          simp
        · rename_i m M
          obtain ⟨J,S,_,_⟩ := chooseMove_good _ _ _ _ M
          split at E
          · contradiction
          · rename_i ts' N' hs' R
            cases E
            have I := ih _ _ _ R
            have X := evolve_mass_lt w L m J S Q
            simp only [List.length_cons]
            omega
          · contradiction

theorem propagate_closed_depth (w fuel : ℕ) (rs : List Row) (L : Ledger) (p : Proof)
    (E : propagate w fuel rs L=.closed p)
    (closeDepth : ∀ q, (∃ rs' L', chooseClose w rs' L'=some q) → proofDepth q=1) :
    proofDepth p≤mass w L+1 := by
  induction fuel generalizing rs L p with
  | zero => contradiction
  | succ n ih =>
    unfold propagate at E
    split at E
    · cases E
      simp [boxClose,proofDepth]
    · rename_i C
      have Q := findConflict_none C
      split at E
      · rename_i z Z
        cases E
        rw [closeDepth _ ⟨_,_,Z⟩]
        omega
      · split at E
        · contradiction
        · rename_i m M
          obtain ⟨J,S,_,_⟩ := chooseMove_good _ _ _ _ M
          split at E
          · rename_i z R
            cases E
            have X := evolve_mass_lt w L m J S Q
            have I := ih _ _ _ R
            simp only [proofDepth]
            omega
          · contradiction
          · contradiction

theorem chooseClose_depth (w : ℕ) (rs : List Row) (L : Ledger) (q : Proof)
    (C : chooseClose w rs L=some q) : proofDepth q=1 := by
  obtain ⟨i,_,E⟩ := List.exists_of_findSome?_eq_some C
  unfold proposeClose at E
  cases R : rs[i]? with
  | none => simp [R] at E
  | some r =>
    cases F : cancelling rs (toGuide w L) (compactTerms r.terms) with
    | none => simp [R,F] at E
    | some u =>
      obtain ⟨us,b⟩ := u
      by_cases T : r.rhs+b<0
      · have P : q=Proof.close ((i,1)::us) := by simpa [R,F,T] using E.symm
        simp [P,proofDepth]
      · simp [R,F,T] at E

theorem wrapHints_depth (hs : List Hint) (p : Proof) :
    proofDepth (wrapHints hs p)=hs.length+proofDepth p := by
  induction hs with
  | nil => simp [wrapHints]
  | cons h hs ih =>
    change 1+proofDepth (wrapHints hs p) = hs.length+1+proofDepth p
    rw [ih]
    omega

set_option maxHeartbeats 900000 in
theorem tryTree_refutation_depth (w fuel : ℕ) (rs : List Row) (L : Ledger)
    (U : verified w rs L) (p : Proof)
    (E : tryTree w fuel rs L=some (.refutation p)) : proofDepth p≤mass w L+1 := by
  induction fuel generalizing rs L p with
  | zero => contradiction
  | succ n ih =>
    have F := propagate_valid w (mass w L+1) rs L U (Nat.lt_succ_self _)
    unfold tryTree at E
    split at E
    · rename_i q P
      have Z : Answer.refutation q=Answer.refutation p := Option.some.inj E
      injection Z with Q
      subst p
      exact propagate_closed_depth w _ rs L q P (by
        rintro z ⟨rs',L',R⟩
        exact chooseClose_depth w rs' L' z R)
    · contradiction
    · rename_i ts N tr P
      have M := propagate_trace_mass w _ rs ts L N tr P
      rw [P] at F
      obtain ⟨_,V,C',_,_⟩ := F
      dsimp only at E
      split at E
      · cases E
      · split at E
        · contradiction
        · rename_i j J
          obtain ⟨JW,B,C⟩ := branchColumn_some J
          let k := pivot N j
          split at E
          · contradiction
          · cases E
          · rename_i p1 E1
            split at E
            · contradiction
            · cases E
            · rename_i p2 E2
              have Z : Answer.refutation (wrapHints tr (.split [(j,1)] k p1 p2))=Answer.refutation p :=
                Option.some.inj E
              injection Z with Q
              subst p
              let left : Move := ⟨⟨[],1,upperRow j k⟩,j,.upper,k⟩
              let right : Move := ⟨⟨[],1,lowerRow j (k+1)⟩,j,.lower,k+1⟩
              have P1 := ih _ _ (evolve_upper_verified w ts N V j k) _ E1
              have P2 := ih _ _ (evolve_lower_verified w ts N V j k) _ E2
              dsimp only [k] at P1 P2
              have H1 := evolve_mass_lt w N left JW C C'
              have H2 := evolve_mass_lt w N right JW (show (N j).lo.val<k+1 by omega) C'
              change mass w (evolve N j .upper (pivot N j))<mass w N at H1
              change mass w (evolve N j .lower (pivot N j+1))<mass w N at H2
              rw [wrapHints_depth]
              simp only [proofDepth]
              have D : max (proofDepth p1) (proofDepth p2)≤mass w N :=
                max_le (by omega) (by omega)
              omega

theorem solveBoxBranch_refutation_depth (A : Numbered) (B : ℕ → ℕ)
    (W : wellScoped A.width A.rows) (p : Proof) (E : solveBoxBranch A B=.refutation p) :
    proofDepth p≤mass A.width (seededLedger A B)+1 := by
  obtain ⟨a,S⟩ := solveBoxBranch_finishes A B W
  have F : solveBoxBranch A B = a := by simp [solveBoxBranch,S]
  rw [E] at F
  subst a
  exact tryTree_refutation_depth _ _ _ _ (seeded_verified A B) p S

def proofNodes : Proof → ℕ
  | .close _ | .point .. => 1
  | .cut _ _ p => 1+proofNodes p
  | .split _ _ p q => 1+proofNodes p+proofNodes q

theorem proofNodes_lt (p : Proof) : proofNodes p < 2^(proofDepth p) := by
  induction p with
  | close => change (1:ℕ)<2; decide
  | point => change (1:ℕ)<2; decide
  | cut _ _ p ih =>
    simp only [proofNodes,proofDepth,Nat.add_comm 1 (proofDepth p),pow_succ]
    have P : 0<(2:ℕ)^(proofDepth p) := Nat.pow_pos (by decide)
    omega
  | split _ _ p q ih ih' =>
    let d := max (proofDepth p) (proofDepth q)
    have L : (2:ℕ)^(proofDepth p) ≤ 2^d := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have R : (2:ℕ)^(proofDepth q) ≤ 2^d := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    change 1+proofNodes p+proofNodes q < 2^(1+d)
    rw [Nat.add_comm 1 d,pow_succ]
    omega

theorem solveBoxBranch_refutation_nodes (A : Numbered) (B : ℕ → ℕ) (W : wellScoped A.width A.rows)
    (p : Proof) (E : solveBoxBranch A B=.refutation p) :
    proofNodes p < 2^(mass A.width (seededLedger A B)+1) :=
  (proofNodes_lt p).trans_le (Nat.pow_le_pow_right (by decide) (solveBoxBranch_refutation_depth A B W p E))

#print axioms propagate_trace_mass
#print axioms solveBoxBranch_refutation_depth
#print axioms solveBoxBranch_refutation_nodes
end BurningVerified.Symbolic.Refute
