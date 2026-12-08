import SmallLeafTotal
set_option maxHeartbeats 6200000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar

theorem boundedTree_height_total (cap : ℕ→ℕ) (plan : PlanOracle) (root : Numbered) (H : ℕ)
    (P : PlannerReady cap plan)
    (X : ∀ t B,SliceTrace plan t root B → matrixHeight B H)
    (Y : TracePayloadReady plan root H) :
    ∀ n t base, SliceTrace plan t root ⟨n,base⟩ →
      wellScoped n base → BoundedRelaxation ⟨n,base⟩ →
      (¬∃ xs,check ⟨n,base⟩ xs=true) →
      ∃ p,boundedTree cap plan (smallSupportOracle (H+1) (selectedSupport (H+1))) n base=some p := by
  let leaf := smallSupportOracle (H+1) (selectedSupport (H+1))
  have ready (A : Numbered) (W : wellScoped A.width A.rows) (B : matrixHeight A (H+1))
      (N : ¬RationalFeasible A.rows) :
      ∃ p,checkedLeaf leaf A=some p := by
    obtain ⟨u,E,F⟩ := selectedSmallLeaf_ready (H+1) A W B N
    exact ⟨.close u,by simp [checkedLeaf,leaf,E,F,Bind.bind,Option.bind]⟩
  intro n
  induction n with
  | zero =>
    intro t base Tr W B N
    exact ready ⟨0,base⟩ W (matrixHeight_mono (Nat.le_succ _) (X _ _ Tr))
      (fun R=>N ((zero_rational_iff _ W).mp R))
  | succ n ih =>
    intro t base Tr W B N
    have Q := matrixHeight_mono (Nat.le_succ _) (X _ _ Tr)
    cases E : checkedLeaf leaf ⟨n+1,base⟩ with
    | some p => exact ⟨p,by simp [boundedTree,← show leaf=smallSupportOracle _ _ from rfl,E]⟩
    | none =>
      have R : RationalFeasible base := by
        by_contra Z
        obtain ⟨p,J⟩ := ready ⟨n+1,base⟩ W Q Z
        rw [E] at J
        contradiction
      obtain ⟨S,V,J,A,L,U⟩ := P n base W B R N
      obtain ⟨MH,Dir,Lev,Left⟩ := Y t n base S Tr V
      let AA : Numbered := ⟨n+1,low (denseTerms S.dir) (S.lo-1)::base⟩
      let EE : Numbered := ⟨n+1,windowEnd S.dir base S.lo S.levels⟩
      have LS : wellScoped AA.width AA.rows := addScopedRow W _ (dense_scope _)
      have UH : matrixHeight EE (H+1) := windowEnd_plus_height S base H MH Dir Lev Left
      have US : wellScoped EE.width EE.rows := end_scope _ _ _ _ W
      have LH : matrixHeight AA (H+1) := by
        intro r I
        rcases List.mem_cons.mp I with rfl|I
        · exact rowHeight_mono (Nat.le_succ _) (low_height _ _ _ Dir Left)
        · exact Q r I
      obtain ⟨l,LE,LC⟩ := selectedSmallLeaf_ready (H+1) AA LS LH L
      obtain ⟨r,RE,RC⟩ := selectedSmallLeaf_ready (H+1) EE US UH U
      have LE' : leaf AA=some l := LE
      have RE' : leaf EE=some r := RE
      have K (a : Numbered) (C : a∈windowChildren S.dir base S.lo S.levels) :
          ∃ p,boundedTree cap plan leaf n a.rows=some p ∧ checkNumbered a p=true ∧ purePlanarTree p=true := by
        obtain ⟨D,SW,BW⟩ := windowChildren_bounded S.dir base S.lo S.levels W B a C
        have F := windowChildren_negative S.dir base S.lo S.levels W N a C
        have T := SliceTrace.step n base S a Tr V C
        obtain ⟨d,rs⟩ := a
        change d=n at D
        subst d
        obtain ⟨p,R⟩ := ih (t+1) rs T SW BW F
        have V := boundedTree_checked cap plan leaf n rs p R
        exact ⟨p,R,V.1,V.2.1⟩
      obtain ⟨ps,PS,CN,OK⟩ := checked_pure_mapM (fun a=>boundedTree cap plan leaf n a.rows) _ K
      rw [children_length] at CN
      dsimp [EE] at RC
      dsimp [AA] at LC
      rw [← CN] at RC OK
      obtain ⟨p,E'⟩ := pureWindowN_total S.dir base S.lo l r ps W A LC RC OK
      exact ⟨p,by
        dsimp [AA,EE] at LE' RE'
        simp [boundedTree,← show leaf=smallSupportOracle _ _ from rfl,E,V,J,LE',RE',PS,E',Bind.bind,Option.bind]⟩

theorem tracePayload_mono {plan : PlanOracle} {A : Numbered} {H K : ℕ} (J : H≤K)
    (P : TracePayloadReady plan A H) : TracePayloadReady plan A K := by
  intro t n base D T E
  obtain ⟨B,Q,R,S⟩ := P t n base D T E
  exact ⟨matrixHeight_mono J B,fun i=>fitsHeight_mono J (Q i),
    fun j T=>fitsHeight_mono J (R j T),fitsHeight_mono J S⟩

/-- Merely the root coefficient/constant height is required. Chart solvability,
    small supports, all slice heights, and both tail budgets are discharged.
    UniformFlatness is an explicit geometrical premise, not an axiom. -/
theorem exists_checked_signedBinary_refutation (c h : ℕ) (G : UniformFlatness c)
    (A : Numbered) (S : wellScoped A.width A.rows) (B : BoundedRelaxation A)
    (R : matrixHeight A h) (N : ¬∃ xs,check A xs=true) :
    ∃ p,checkNumbered A p=true ∧ purePlanarTree p=true ∧
      integerBitUnits (proofIntegers p)≤signedBinaryBudget c A.width
        (selectedGlobalHeight c h A.width+1) A.rows.length := by
  have ⟨X,Y⟩ := selected_trace_matrix_and_payload c h A R
  have T : SliceTrace (selectedPlan c) 0 A ⟨A.width,A.rows⟩ := by
    have E : (⟨A.width,A.rows⟩ : Numbered)=A := by cases A; rfl
    rw [E]
    exact SliceTrace.root A
  have P : PlannerReady (cubicLevelCap c) (selectedPlan c) := selectedPlanner_ready c G
  obtain ⟨p,E⟩ := boundedTree_height_total _ _ A _ P X Y _ _ _ T S B N
  exact ⟨p,boundedTree_signedBinary c _ (selectedPlan c) (selectedSupport _) A
    (tracePayload_mono (Nat.le_succ _) Y) p E⟩

#print axioms exists_checked_signedBinary_refutation
end BurningVerified.Symbolic.Refute.Transport
