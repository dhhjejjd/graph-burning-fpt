import DimRefute
import GraphBand
set_option maxHeartbeats 2500000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

theorem rational_addBox (A : Numbered) (b : ℕ) :
    BoundedRelaxation (addBox A (fun _=>b)) := by
  refine ⟨(b:ℚ),by positivity,?_⟩
  intro v V i I
  have G (r : Row) (H : r∈[lowerRow i (-(b:ℤ)),upperRow i (b:ℤ)]) :
      r∈(addBox A (fun _=>b)).rows :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr I,H⟩)
  have L := V (lowerRow i (-(b:ℤ))) (G _ (by simp))
  have U := V (upperRow i (b:ℤ)) (G _ (by simp))
  have L' : -(b:ℚ)≤v i := by
    change Holds v (lowerRow i (-(b:ℤ))) at L
    have X : -v i≤(b:ℚ) := by simpa [Holds,lowerRow,lin] using L
    linarith
  have U' : v i≤(b:ℚ) := by
    change Holds v (upperRow i (b:ℤ)) at U
    simpa [Holds,upperRow,lin] using U
  exact abs_le.mpr ⟨L',U'⟩

end BurningVerified.Symbolic.Refute.Transport

namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport
variable {h c : ℕ}

def dimensionalSweep (G : Corridors (Fin h) (Fin c)) (k : ℕ) : Option (List Proof) :=
  (matrices G k).mapM dimensionalProof

theorem dimensionalSweep_sound (G : Corridors (Fin h) (Fin c)) (k : ℕ) (ps : List Proof)
    (H : dimensionalSweep G k=some ps) : refute G k ps=true := by
  have L (as : List Numbered) (ps : List Proof) (E : as.mapM dimensionalProof=some ps) :
      scan id as ps=true := by
    induction as generalizing ps with
    | nil =>
      cases E
      rfl
    | cons a as ih =>
      cases A : dimensionalProof a with
      | none => simp [List.mapM_cons,A] at E
      | some p =>
        cases B : as.mapM dimensionalProof with
        | none => simp [List.mapM_cons,A,B] at E
        | some qs =>
          have J : p::qs=ps := by simpa [List.mapM_cons,A,B] using E
          subst ps
          simp [scan,dimensionalProof_sound a p A,ih _ B]
  have V := L _ _ H
  rw [matrices,scan_map_eq] at V
  exact V

theorem dimensionalSweep_complete (G : Corridors (Fin h) (Fin c)) (k : ℕ)
    (N : ¬BandSymbolicFeasible G k) : ∃ ps,dimensionalSweep G k=some ps := by
  apply Exists.imp (fun ps (A : _ ∧ _ ∧ _) => A.1)
    (checked_mapM dimensionalProof (matrices G k) ?_)
  intro A R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
  have W := boxMatrix_scoped (m:=k) s
  have B : BoundedRelaxation (boxMatrix k s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix k s) xs=true := fun E =>
    N ((matrices_exact G k).mp ⟨boxMatrix k s,R,E⟩)
  obtain ⟨p,P⟩ := (dimensionalProof_exact _ W B).mpr K
  exact ⟨p,P,dimensionalProof_sound _ _ P⟩

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix Refute

def synthesizeDimensionalLower (A : RawInput) (k : ℕ) : Option (List Proof) :=
  if H : 0<A.names.size then dimensionalSweep (A.compactAuto H).net k else none

theorem synthesizeDimensionalLower_checked (A : RawInput) (k : ℕ) (ps : List Proof)
    (H : synthesizeDimensionalLower A k=some ps) : fastRefute A k ps=true := by
  unfold synthesizeDimensionalLower at H
  split at H
  · rename_i W
    simpa only [fastRefute,dif_pos W] using dimensionalSweep_sound _ _ _ H
  · contradiction

theorem synthesizeDimensionalLower_exact (A : RawInput) (k : ℕ) :
    (∃ ps,synthesizeDimensionalLower A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (synthesizeDimensionalLower_checked A k ps H)
  · intro N
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact N ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    obtain ⟨ps,P⟩ := dimensionalSweep_complete (A.compactAuto H).net k
      (fun E=>N ((raw_symbolic A k H).mp E))
    exact ⟨ps,by simp [synthesizeDimensionalLower,H,P]⟩

def verifyDimensionalOptimum (A : RawInput) (P : Json) : Bool :=
  match A.m with
  | 0 => verifyFastOptimum A P []
  | k+1 =>
    match synthesizeDimensionalLower A k with
    | none => false
    | some ps => verifyFastOptimum A P ps

theorem verifyDimensionalOptimum_sound (A : RawInput) (P : Json)
    (H : verifyDimensionalOptimum A P=true) : burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  cases K : A.m with
  | zero =>
    have G := verifyFastOptimum_sound A P [] (by simpa [verifyDimensionalOptimum,K] using H)
    simpa only [K] using G
  | succ k =>
    cases E : synthesizeDimensionalLower A k with
    | none => simp [verifyDimensionalOptimum,K,E] at H
    | some ps =>
      have G := verifyFastOptimum_sound A P ps (by simpa [verifyDimensionalOptimum,K,E] using H)
      simpa only [K] using G

theorem verifyDimensionalOptimum_exact (A : RawInput) :
    (∃ P,verifyDimensionalOptimum A P=true) ↔
      burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  constructor
  · rintro ⟨P,H⟩
    exact verifyDimensionalOptimum_sound A P H
  · intro H
    obtain ⟨P,ps,J⟩ := (verifyFastOptimum_exact A).mpr H
    cases K : A.m with
    | zero =>
      refine ⟨P,?_⟩
      simp only [verifyDimensionalOptimum,K]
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
      obtain ⟨qs,Q⟩ := (synthesizeDimensionalLower_exact A k).mpr H'
      refine ⟨P,?_⟩
      simp only [verifyDimensionalOptimum,K,Q]
      have E := synthesizeDimensionalLower_checked A k qs Q
      by_cases X : 0<A.names.size
      · simp only [verifyFastOptimum,dif_pos X] at J ⊢
        cases R : checkRawRun (A.compress X) P with
        | error e => simp [R] at J
        | ok w => simpa [R,fastLower,K] using E
      · simp [fastRefute,X] at E

def verifyDimensionalOptimumText (raw plan : String) : Bool :=
  match readRawText raw,Json.parse plan with
  | .ok A,.ok P => verifyDimensionalOptimum A P
  | _,_ => false

theorem verifyDimensionalOptimumText_sound (raw plan : String)
    (H : verifyDimensionalOptimumText raw plan=true) :
    ∃ A,readRawText raw=.ok A ∧ burns A A.m ∧ ∀ d<A.m,¬burns A d := by
  unfold verifyDimensionalOptimumText at H
  split at H
  · rename_i A P U V
    exact ⟨A,U,verifyDimensionalOptimum_sound A P H⟩
  · contradiction

#print axioms Refute.Transport.rational_addBox
#print axioms synthesizeDimensionalLower_exact
#print axioms verifyDimensionalOptimum_exact
#print axioms verifyDimensionalOptimumText_sound
end BurningVerified.Named
