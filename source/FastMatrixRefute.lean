import FastMatrixBox
import RefuteCodec
import RefuteWire
import FastRunWire
set_option maxHeartbeats 1200000

namespace BurningVerified.Symbolic.FastMatrix

variable {h c : ℕ} {G : Corridors (Fin h) (Fin c)}

def matrix (s : System G) : Numbered := toNumbered (compileSystem s.2)

def matrices (G : Corridors (Fin h) (Fin c)) (m : ℕ) : List Numbered :=
  (schedule G m).map (boxMatrix m)

theorem matrix_exact (s : System G) :
    (∃ xs, check (matrix s) xs=true) ↔ satisfies s := by
  constructor
  · rintro ⟨xs,H⟩
    have E := ((check_iff _ _).mp H).2
    obtain ⟨v,V⟩ := (number_feasible_iff (compileSystem s.2)).mp ⟨_,E⟩
    exact ⟨v,(compileSystem_exact v s.2).mp V⟩
  · rintro ⟨v,V⟩
    exact ⟨_,normalized_model_complete _ v ((compileSystem_exact v s.2).mpr V)⟩

theorem matrices_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ A∈matrices G m, ∃ xs, check A xs=true) ↔ BandSymbolicFeasible G m := by
  rw [← schedule_exact]
  simp only [matrices,List.mem_map]
  constructor
  · rintro ⟨_,⟨s,S,rfl⟩,H⟩
    exact ⟨s,S,(boxMatrix_exact S).mp H⟩
  · rintro ⟨s,S,H⟩
    exact ⟨_,⟨s,S,rfl⟩,(boxMatrix_exact S).mpr H⟩

def refute (G : Corridors (Fin h) (Fin c)) (m : ℕ) (ps : List Refute.Proof) : Bool :=
  Refute.scan (boxMatrix m) (schedule G m) ps

theorem refute_length (G : Corridors (Fin h) (Fin c)) (m : ℕ) (ps : List Refute.Proof)
    (H : refute G m ps=true) : ps.length=(matrices G m).length := by
  rw [matrices,List.length_map]
  exact Refute.scan_length _ _ _ H

theorem refute_sound (G : Corridors (Fin h) (Fin c)) (m : ℕ) (ps : List Refute.Proof)
    (H : refute G m ps=true) : ¬BandSymbolicFeasible G m := by
  intro B
  obtain ⟨s,S,V⟩ := (schedule_exact G m).mpr B
  exact Refute.scan_sound _ _ _ H s S ((boxMatrix_exact S).mpr V)

theorem refute_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ ps, refute G m ps=true) ↔ ¬BandSymbolicFeasible G m := by
  constructor
  · rintro ⟨ps,H⟩
    exact refute_sound G m ps H
  · intro B
    unfold refute
    apply Refute.scan_complete
    intro s S
    apply Refute.checkNumbered_complete_bounded (boxMatrix m s)
      (boxMatrix_scoped s) (Refute.addBox_interval (matrix s) (fun _ => RawBox G m))
    intro H
    exact B ((schedule_exact G m).mp ⟨s,S,(boxMatrix_exact S).mp H⟩)

#print axioms matrices_exact
#print axioms refute_sound
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Symbolic FastMatrix HistoryIO FastRecovery Lean

def fastRefute (A : RawInput) (k : ℕ) (ps : List Refute.Proof) : Bool :=
  if H : 0<A.names.size then FastMatrix.refute (A.compactAuto H).net k ps else false

theorem raw_symbolic (A : RawInput) (k : ℕ) (E : 0<A.names.size) :
    BandSymbolicFeasible (A.compactAuto E).net k ↔ burns A k := by
  have K := (withBudget A k).fastBandAffine_exact
  change (if H : 0<A.names.size then
    FastBandAffineFeasible (A.compactAuto H).net k else True) ↔ burns A k at K
  rw [dif_pos E] at K
  exact ((band_affine_iff _).symm.trans (fast_band_affine_iff _).symm).trans K

theorem fastRefute_sound (A : RawInput) (k : ℕ) (ps : List Refute.Proof)
    (H : fastRefute A k ps=true) : ¬burns A k := by
  unfold fastRefute at H
  split at H
  · rename_i E
    exact fun B => refute_sound _ _ _ H ((raw_symbolic A k E).mpr B)
  · contradiction

theorem fastRefute_exact (A : RawInput) (k : ℕ) :
    (∃ ps,fastRefute A k ps=true) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,S⟩; exact fastRefute_sound A k ps S
  · intro B
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact B ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    have B' := fun V => B ((raw_symbolic A k H).mp V)
    simpa only [fastRefute,dif_pos H] using (refute_exact _ k).mpr B'

def fastLower (A : RawInput) (k : ℕ) (ps : List Refute.Proof) : Bool :=
  match k with | 0 => ps.isEmpty | t+1 => fastRefute A t ps

theorem fastLower_sound (A : RawInput) (k : ℕ) (ps : List Refute.Proof)
    (H : fastLower A k ps=true) : ∀ d<k, ¬burns A d := by
  intro d D B
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨t,T,ss,L,C⟩ := B
    exact fastRefute_sound A k ps H ⟨t,T.trans (by omega),ss,L,C⟩

def emptyPlan : Json → Bool
  | .null => true
  | _ => false

/-- The supplied positive document is checked against the original graph.
    The negative bundle contains only proofs, never supplied matrices. -/
def verifyFastOptimum (A : RawInput) (J : Json) (ps : List Refute.Proof) : Bool :=
  if H : 0<A.names.size then
    match checkRawRun (A.compress H) J with
    | .error _ => false
    | .ok _ => fastLower A A.m ps
  else A.m==0 && emptyPlan J && ps.isEmpty

theorem verifyFastOptimum_sound (A : RawInput) (J : Json) (ps : List Refute.Proof)
    (H : verifyFastOptimum A J ps=true) :
    burns A A.m ∧ (∀ d<A.m, ¬burns A d) := by
  unfold verifyFastOptimum at H
  split at H
  · rename_i E
    split at H
    · contradiction
    · rename_i W K
      exact ⟨checkRawRun_sound _ _ W K,fastLower_sound _ _ _ H⟩
  · rename_i E
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    have Z : A.names.size=0 := by omega
    exact ⟨⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast Z v)⟩,by omega⟩

theorem verifyFastOptimum_exact (A : RawInput) :
    (∃ J ps, verifyFastOptimum A J ps=true) ↔
    burns A A.m ∧ (∀ d<A.m, ¬burns A d) := by
  constructor
  · rintro ⟨J,ps,H⟩
    exact verifyFastOptimum_sound A J ps H
  · rintro ⟨B,L⟩
    by_cases H : 0<A.names.size
    · obtain ⟨J,W,E⟩ := (checkRawRun_iff_burnable (A.compress H)).mpr B
      have neg : ∃ ps, fastLower A A.m ps=true := by
        cases K : A.m with
        | zero => exact ⟨[],by simp [fastLower]⟩
        | succ k =>
          simpa [fastLower,K] using (fastRefute_exact A k).mpr (L k (by omega))
      obtain ⟨ps,S⟩ := neg
      exact ⟨J,ps,by simp [verifyFastOptimum,H,E,S]⟩
    · have E : A.names.size=0 := by omega
      have Z : A.m=0 := by
        by_contra! P
        exact (L 0 (by omega)) ⟨0,le_rfl,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
      exact ⟨Json.null,[],by simp [verifyFastOptimum,H,Z,emptyPlan]⟩

def verifyFastOptimumText (raw plan bundle : String) (depth : ℕ) : Bool :=
  match readRawText raw,Json.parse plan,Refute.readBundleText depth bundle with
  | .ok A,.ok J,.ok ps => verifyFastOptimum A J ps
  | _,_,_ => false

theorem verifyFastOptimumText_sound (raw plan bundle : String) (depth : ℕ)
    (H : verifyFastOptimumText raw plan bundle depth=true) :
    ∃ A, readRawText raw=.ok A ∧ burns A A.m ∧ ∀ k<A.m, ¬burns A k := by
  unfold verifyFastOptimumText at H
  split at H
  · rename_i A J ps B C D
    exact ⟨A,B,verifyFastOptimum_sound A J ps H⟩
  · contradiction

#print axioms fastRefute_sound
#print axioms verifyFastOptimumText_sound
end BurningVerified.Named

#print axioms BurningVerified.Named.verifyFastOptimum_exact
