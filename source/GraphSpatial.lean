import SpatialAuto
import GraphDimRefute
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar
variable {h c : ℕ}

def spatialSweep (G : Corridors (Fin h) (Fin c)) (k : ℕ) : Option (List Proof) :=
  (matrices G k).mapM spatialFirst

theorem spatialSweep_sound (G : Corridors (Fin h) (Fin c)) (k : ℕ) (ps : List Proof)
    (H : spatialSweep G k=some ps) : refute G k ps=true := by
  have L (as : List Numbered) (ps : List Proof) (E : as.mapM spatialFirst=some ps) :
      scan id as ps=true := by
    induction as generalizing ps with
    | nil =>
      cases E
      rfl
    | cons a as ih =>
      cases A : spatialFirst a with
      | none => simp [List.mapM_cons,A] at E
      | some p =>
        cases B : as.mapM spatialFirst with
        | none => simp [List.mapM_cons,A,B] at E
        | some qs =>
          have J : p::qs=ps := by simpa [List.mapM_cons,A,B] using E
          subst ps
          simp [scan,spatialFirst_sound a p A,ih _ B]
  have V := L _ _ H
  rw [matrices,scan_map_eq] at V
  exact V

theorem spatialSweep_complete (G : Corridors (Fin h) (Fin c)) (k : ℕ)
    (N : ¬BandSymbolicFeasible G k) : ∃ ps,spatialSweep G k=some ps := by
  apply Exists.imp (fun ps (A : _ ∧ _ ∧ _) => A.1)
    (checked_mapM spatialFirst (matrices G k) ?_)
  intro A R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
  have W := boxMatrix_scoped (m:=k) s
  have B : BoundedRelaxation (boxMatrix k s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix k s) xs=true := fun E =>
    N ((matrices_exact G k).mp ⟨boxMatrix k s,R,E⟩)
  obtain ⟨p,P⟩ := (spatialFirst_exact _ W B).mpr K
  exact ⟨p,P,spatialFirst_sound _ _ P⟩

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix Refute

def synthesizeSpatialLower (A : RawInput) (k : ℕ) : Option (List Proof) :=
  if H : 0<A.names.size then spatialSweep (A.compactAuto H).net k else none

theorem synthesizeSpatialLower_checked (A : RawInput) (k : ℕ) (ps : List Proof)
    (H : synthesizeSpatialLower A k=some ps) : fastRefute A k ps=true := by
  unfold synthesizeSpatialLower at H
  split at H
  · rename_i W
    simpa only [fastRefute,dif_pos W] using spatialSweep_sound _ _ _ H
  · contradiction

theorem synthesizeSpatialLower_exact (A : RawInput) (k : ℕ) :
    (∃ ps,synthesizeSpatialLower A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (synthesizeSpatialLower_checked A k ps H)
  · intro N
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact N ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    obtain ⟨ps,P⟩ := spatialSweep_complete (A.compactAuto H).net k
      (fun E=>N ((raw_symbolic A k H).mp E))
    exact ⟨ps,by simp [synthesizeSpatialLower,H,P]⟩

def verifySpatialOptimum (A : RawInput) (P : Json) : Bool :=
  match A.m with
  | 0 => verifyFastOptimum A P []
  | k+1 =>
    match synthesizeSpatialLower A k with
    | none => false
    | some ps => verifyFastOptimum A P ps

theorem verifySpatialOptimum_sound (A : RawInput) (P : Json)
    (H : verifySpatialOptimum A P=true) : burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  cases K : A.m with
  | zero =>
    have G := verifyFastOptimum_sound A P [] (by simpa [verifySpatialOptimum,K] using H)
    simpa only [K] using G
  | succ k =>
    cases E : synthesizeSpatialLower A k with
    | none => simp [verifySpatialOptimum,K,E] at H
    | some ps =>
      have G := verifyFastOptimum_sound A P ps (by simpa [verifySpatialOptimum,K,E] using H)
      simpa only [K] using G

theorem verifySpatialOptimum_exact (A : RawInput) :
    (∃ P,verifySpatialOptimum A P=true) ↔
      burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  constructor
  · rintro ⟨P,H⟩
    exact verifySpatialOptimum_sound A P H
  · intro H
    obtain ⟨P,ps,J⟩ := (verifyFastOptimum_exact A).mpr H
    cases K : A.m with
    | zero =>
      refine ⟨P,?_⟩
      simp only [verifySpatialOptimum,K]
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
      obtain ⟨qs,Q⟩ := (synthesizeSpatialLower_exact A k).mpr H'
      refine ⟨P,?_⟩
      simp only [verifySpatialOptimum,K,Q]
      have E := synthesizeSpatialLower_checked A k qs Q
      by_cases X : 0<A.names.size
      · simp only [verifyFastOptimum,dif_pos X] at J ⊢
        cases R : checkRawRun (A.compress X) P with
        | error e => simp [R] at J
        | ok w => simpa [R,fastLower,K] using E
      · simp [fastRefute,X] at E

def verifySpatialOptimumText (raw plan : String) : Bool :=
  match readRawText raw,Json.parse plan with
  | .ok A,.ok P => verifySpatialOptimum A P
  | _,_ => false

theorem verifySpatialOptimumText_sound (raw plan : String)
    (H : verifySpatialOptimumText raw plan=true) :
    ∃ A,readRawText raw=.ok A ∧ burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  unfold verifySpatialOptimumText at H
  split at H
  · rename_i A P U V
    exact ⟨A,U,verifySpatialOptimum_sound A P H⟩
  · contradiction

#print axioms synthesizeSpatialLower_exact
#print axioms verifySpatialOptimum_exact
#print axioms verifySpatialOptimumText_sound
end BurningVerified.Named
