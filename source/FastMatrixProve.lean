import FastMatrixRefute
import FourierWitness
set_option maxHeartbeats 1200000

namespace BurningVerified.Symbolic.FastMatrix
open Refute
variable {h c : ℕ} {G : Corridors (Fin h) (Fin c)}

def caseAnswer (m : ℕ) (s : System G) : Answer :=
  Fourier.solveWithFourier 192 (matrix s) (fun _ => RawBox G m)

theorem caseAnswer_valid (m : ℕ) (s : System G) :
    (caseAnswer m s).valid (boxMatrix m s).width (boxMatrix m s).rows :=
  Fourier.solveWithFourier_valid _ _ _ (fun _ R _ T => column_valid _ R T)

def buildProofs (m : ℕ) : List (System G) → Option (List Proof)
  | [] => some []
  | s::ss =>
    match caseAnswer m s with
    | .model _ => none
    | .refutation p => (buildProofs m ss).map (p::·)

theorem buildProofs_sound (m : ℕ) (ss : List (System G)) (ps : List Proof)
    (H : buildProofs m ss=some ps) : scan (boxMatrix m) ss ps=true := by
  induction ss generalizing ps with
  | nil => cases H; rfl
  | cons s ss ih =>
    cases E : caseAnswer m s with
    | model xs => simp [buildProofs,E] at H
    | refutation p =>
      have V := caseAnswer_valid m s
      rw [E] at V
      obtain ⟨qs,Q,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [buildProofs,E] using H :
        (buildProofs m ss).map (p::·)=some ps)
      have C : checkNumbered (boxMatrix m s) p=true := by
        simp only [checkNumbered,Bool.and_eq_true]
        exact ⟨List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
          (fun t T => decide_eq_true (boxMatrix_scoped s r R t T))),V⟩
      simp [scan,C,ih _ Q]

theorem buildProofs_complete (m : ℕ) (ss : List (System G))
    (H : ∀ s∈ss, ¬∃ xs,check (boxMatrix m s) xs=true) :
    ∃ ps,buildProofs m ss=some ps := by
  induction ss with
  | nil => exact ⟨[],rfl⟩
  | cons s ss ih =>
    have V := caseAnswer_valid m s
    cases E : caseAnswer m s with
    | model xs =>
      rw [E] at V
      exact (H _ (by simp) ⟨xs,V⟩).elim
    | refutation p =>
      obtain ⟨ps,R⟩ := ih (fun j J => H j (List.mem_cons_of_mem _ J))
      exact ⟨p::ps,by simp [buildProofs,E,R]⟩

def certifyNo (G : Corridors (Fin h) (Fin c)) (m : ℕ) : Option (List Proof) :=
  buildProofs m (schedule G m)

theorem certifyNo_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) :
    (∃ ps, certifyNo G m=some ps) ↔ ¬BandSymbolicFeasible G m := by
  constructor
  · rintro ⟨ps,P⟩
    exact refute_sound G m ps (buildProofs_sound _ _ _ P)
  · intro B
    apply buildProofs_complete
    intro s S T
    exact B ((schedule_exact G m).mp ⟨s,S,(boxMatrix_exact S).mp T⟩)

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Symbolic FastMatrix

def makeFastRefute (A : RawInput) (k : ℕ) : Option (List Refute.Proof) :=
  if H : 0<A.names.size then certifyNo (A.compactAuto H).net k else none

theorem makeFastRefute_verified (A : RawInput) (k : ℕ) (ps : List Refute.Proof)
    (H : makeFastRefute A k=some ps) : fastRefute A k ps=true := by
  unfold makeFastRefute at H
  split at H
  · rename_i E
    simp only [fastRefute,dif_pos E]
    exact buildProofs_sound _ _ _ H
  · contradiction

theorem makeFastRefute_exact (A : RawInput) (k : ℕ) :
    (∃ ps, makeFastRefute A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (makeFastRefute_verified A k ps H)
  · intro B
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact B ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    simpa only [makeFastRefute,dif_pos H] using
      (certifyNo_exact _ _).mpr (fun F => B ((raw_symbolic A k H).mp F))

#print axioms makeFastRefute_verified
#print axioms makeFastRefute_exact
end BurningVerified.Named
