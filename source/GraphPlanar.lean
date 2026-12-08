import PlanarFallback
import GraphDimRefute
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar
variable {h c : ℕ}

def planarSweep (G : Corridors (Fin h) (Fin c)) (k : ℕ) : Option (List Proof) :=
  (matrices G k).mapM planarFirst

theorem planarSweep_sound (G : Corridors (Fin h) (Fin c)) (k : ℕ) (ps : List Proof)
    (H : planarSweep G k=some ps) : refute G k ps=true := by
  have L (as : List Numbered) (ps : List Proof) (E : as.mapM planarFirst=some ps) :
      scan id as ps=true := by
    induction as generalizing ps with
    | nil =>
      cases E
      rfl
    | cons a as ih =>
      cases A : planarFirst a with
      | none => simp [List.mapM_cons,A] at E
      | some p =>
        cases B : as.mapM planarFirst with
        | none => simp [List.mapM_cons,A,B] at E
        | some qs =>
          have J : p::qs=ps := by simpa [List.mapM_cons,A,B] using E
          subst ps
          simp [scan,planarFirst_sound a p A,ih _ B]
  have V := L _ _ H
  rw [matrices,scan_map_eq] at V
  exact V

theorem planarSweep_complete (G : Corridors (Fin h) (Fin c)) (k : ℕ)
    (N : ¬BandSymbolicFeasible G k) : ∃ ps,planarSweep G k=some ps := by
  apply Exists.imp (fun ps (A : _ ∧ _ ∧ _) => A.1)
    (checked_mapM planarFirst (matrices G k) ?_)
  intro A R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
  have W := boxMatrix_scoped (m:=k) s
  have B : BoundedRelaxation (boxMatrix k s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix k s) xs=true := fun E =>
    N ((matrices_exact G k).mp ⟨boxMatrix k s,R,E⟩)
  obtain ⟨p,P⟩ := (planarFirst_exact _ W B).mpr K
  exact ⟨p,P,planarFirst_sound _ _ P⟩

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix Refute

def synthesizePlanarLower (A : RawInput) (k : ℕ) : Option (List Proof) :=
  if H : 0<A.names.size then planarSweep (A.compactAuto H).net k else none

theorem synthesizePlanarLower_checked (A : RawInput) (k : ℕ) (ps : List Proof)
    (H : synthesizePlanarLower A k=some ps) : fastRefute A k ps=true := by
  unfold synthesizePlanarLower at H
  split at H
  · rename_i W
    simpa only [fastRefute,dif_pos W] using planarSweep_sound _ _ _ H
  · contradiction

theorem synthesizePlanarLower_exact (A : RawInput) (k : ℕ) :
    (∃ ps,synthesizePlanarLower A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (synthesizePlanarLower_checked A k ps H)
  · intro N
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact N ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    obtain ⟨ps,P⟩ := planarSweep_complete (A.compactAuto H).net k
      (fun E=>N ((raw_symbolic A k H).mp E))
    exact ⟨ps,by simp [synthesizePlanarLower,H,P]⟩

def verifyPlanarOptimum (A : RawInput) (P : Json) : Bool :=
  match A.m with
  | 0 => verifyFastOptimum A P []
  | k+1 =>
    match synthesizePlanarLower A k with
    | none => false
    | some ps => verifyFastOptimum A P ps

theorem verifyPlanarOptimum_sound (A : RawInput) (P : Json)
    (H : verifyPlanarOptimum A P=true) : burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  cases K : A.m with
  | zero =>
    have G := verifyFastOptimum_sound A P [] (by simpa [verifyPlanarOptimum,K] using H)
    simpa only [K] using G
  | succ k =>
    cases E : synthesizePlanarLower A k with
    | none => simp [verifyPlanarOptimum,K,E] at H
    | some ps =>
      have G := verifyFastOptimum_sound A P ps (by simpa [verifyPlanarOptimum,K,E] using H)
      simpa only [K] using G

theorem verifyPlanarOptimum_exact (A : RawInput) :
    (∃ P,verifyPlanarOptimum A P=true) ↔
      burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  constructor
  · rintro ⟨P,H⟩
    exact verifyPlanarOptimum_sound A P H
  · intro H
    obtain ⟨P,ps,J⟩ := (verifyFastOptimum_exact A).mpr H
    cases K : A.m with
    | zero =>
      refine ⟨P,?_⟩
      simp only [verifyPlanarOptimum,K]
      by_cases E : 0<A.names.size
      · simp only [verifyFastOptimum,dif_pos E] at J ⊢
        cases R : checkRawRun (A.compress E) P with
        | error e => simp [R] at J
        | ok w => simp [fastLower,K]
      · simp only [verifyFastOptimum,dif_neg E,K,BEq.rfl,Bool.true_and] at J ⊢
        simp only [Bool.and_eq_true] at J
        simpa using J.1
    | succ k =>
      have H' : ¬burns A k := H.2 k (by omega)
      obtain ⟨qs,Q⟩ := (synthesizePlanarLower_exact A k).mpr H'
      refine ⟨P,?_⟩
      simp only [verifyPlanarOptimum,K,Q]
      have E := synthesizePlanarLower_checked A k qs Q
      by_cases X : 0<A.names.size
      · simp only [verifyFastOptimum,dif_pos X] at J ⊢
        cases R : checkRawRun (A.compress X) P with
        | error e => simp [R] at J
        | ok w => simpa [R,fastLower,K] using E
      · simp [fastRefute,X] at E

def verifyPlanarOptimumText (raw plan : String) : Bool :=
  match readRawText raw,Json.parse plan with
  | .ok A,.ok P => verifyPlanarOptimum A P
  | _,_ => false

theorem verifyPlanarOptimumText_sound (raw plan : String)
    (H : verifyPlanarOptimumText raw plan=true) :
    ∃ A,readRawText raw=.ok A ∧ burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  unfold verifyPlanarOptimumText at H
  split at H
  · rename_i A P U V
    exact ⟨A,U,verifyPlanarOptimum_sound A P H⟩
  · contradiction

#print axioms synthesizePlanarLower_exact
#print axioms verifyPlanarOptimum_exact
#print axioms verifyPlanarOptimumText_sound
end BurningVerified.Named
