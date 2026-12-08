import WindowPayload
set_option maxHeartbeats 5300000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def capsAt (D H : ℕ) : ℕ→PayloadCaps
  | 0=>baseCaps D H
  | n+1=>growCaps D H (capsAt D H n)

theorem farkasHeight_width_mono (h : ℕ) {d D : ℕ} (H : d≤D) :
    farkasHeight d h≤farkasHeight D h := by
  unfold farkasHeight
  exact Nat.mul_le_mul (by omega) (by omega)

theorem supportOracle_payload (D H : ℕ) (support : Numbered→Option (List ℕ)) (A : Numbered)
    (W : A.width≤D) (us : List Use) (E : smallSupportOracle H support A=some us) :
    LeafPayload D H us := by
  obtain ⟨_,S,P⟩ := smallSupportOracle_checked H support A us E
  exact ⟨S.trans (by change A.width+1≤D+1;omega),fun u U=>(P u U).trans
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (farkasHeight_width_mono H W))⟩

theorem checkedSmallLeaf_payload (D H : ℕ) (support : Numbered→Option (List ℕ)) (A : Numbered)
    (W : A.width≤D) (p : Proof) (E : checkedLeaf (smallSupportOracle H support) A=some p) :
    ∃ us,p=.close us ∧ LeafPayload D H us := by
  unfold checkedLeaf at E
  obtain ⟨us,U,E⟩ := Option.bind_eq_some_iff.mp E
  dsimp only at E
  split at E
  · cases E
    exact ⟨us,rfl,supportOracle_payload D H support A W us U⟩
  · contradiction

def TracePayloadReady (plan : PlanOracle) (root : Numbered) (H : ℕ) : Prop :=
  ∀ t n base P,SliceTrace plan t root ⟨n+1,base⟩ → plan n base=some P →
    matrixHeight ⟨n+1,base⟩ H ∧ (∀ i,fitsHeight H (P.dir i)) ∧
      (∀ j<P.levels,fitsHeight H (P.lo+(j:ℤ))) ∧ fitsHeight H (P.lo-1)

theorem mapM_forall_payload {α : Type*} (f : α→Option Proof) (xs : List α)
    (ps : List Proof) (C : PayloadCaps) (H : xs.mapM f=some ps)
    (W : ∀ x∈xs,∀ p,f x=some p → C.holds p) :
    ∀ p∈ps,C.holds p := by
  induction xs generalizing ps with
  | nil => cases H; simp
  | cons a as ih =>
    simp only [List.mapM_cons] at H
    obtain ⟨p,P,H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨ps',Q,H⟩ := Option.bind_eq_some_iff.mp H
    cases H
    intro r R
    rcases List.mem_cons.mp R with J|R
    · rw [J]
      exact W a (by simp) p P
    · exact ih _ Q (fun x X=>W x (List.mem_cons_of_mem _ X)) r R

theorem boundedTree_payload (D H : ℕ) (support : Numbered→Option (List ℕ))
    (cap : ℕ→ℕ) (plan : PlanOracle) (root : Numbered) (R : root.width≤D)
    (V : TracePayloadReady plan root H)
    (n t : ℕ) (base : List Row) (p : Proof)
    (T : SliceTrace plan t root ⟨n,base⟩)
    (E : boundedTree cap plan (smallSupportOracle H support) n base=some p) :
    (capsAt D H n).holds p := by
  induction n generalizing base p t with
  | zero =>
    obtain ⟨us,rfl,P⟩ := checkedSmallLeaf_payload D H support ⟨0,base⟩ (Nat.zero_le _) p E
    exact P
  | succ n ih =>
    have Z : n+1≤D := T.width_le.trans R
    unfold boundedTree at E
    split at E
    · rename_i z E'
      rw [← Option.some.inj E]
      obtain ⟨us,rfl,F⟩ := checkedSmallLeaf_payload D H support ⟨n+1,base⟩ Z z E'
      exact growCaps_leaf D H (capsAt D H n) F
    · obtain ⟨P,Y,E⟩ := Option.bind_eq_some_iff.mp E
      split at E
      · obtain ⟨l,L,E⟩ := Option.bind_eq_some_iff.mp E
        obtain ⟨r,F,E⟩ := Option.bind_eq_some_iff.mp E
        obtain ⟨ps,PS,E⟩ := Option.bind_eq_some_iff.mp E
        obtain ⟨B,A,K,J⟩ := V t n base P T Y
        have M := mapM_length _ _ _ PS
        rw [children_length] at M
        have All : ∀ q∈ps,(capsAt D H n).holds q := by
          apply mapM_forall_payload _ _ _ _ PS
          intro child C q Q
          have Z' := windowChild_width _ _ _ _ child C
          have Tr := SliceTrace.step n base P child T Y C
          have J' : (⟨n,child.rows⟩ : Numbered)=child := by cases child; cases Z'; rfl
          rw [← J'] at Tr
          exact ih (t+1) child.rows q Tr Q
        exact pureWindowN_payload D H Z P.dir base P.lo l r ps p (capsAt D H n) E B A
          (by rw [M];exact K) J All
          (supportOracle_payload D H support _ Z l L) (supportOracle_payload D H support _ Z r F)
      · contradiction

#print axioms boundedTree_payload
end BurningVerified.Symbolic.Refute.Transport
