import CertifiedRoute8
import GraphDimRefute
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar Refute.Spatial
variable {h c : ℕ}

def certifiedSweep8 (G : Corridors (Fin h) (Fin c)) (k : ℕ) : Option (List Proof) :=
  (matrices G k).mapM certifiedFirst8

theorem certifiedSweep8_sound (G : Corridors (Fin h) (Fin c)) (k : ℕ) (ps : List Proof)
    (H : certifiedSweep8 G k=some ps) : refute G k ps=true := by
  have L (as : List Numbered) (ps : List Proof) (E : as.mapM certifiedFirst8=some ps) :
      scan id as ps=true := by
    induction as generalizing ps with
    | nil =>
      cases E
      rfl
    | cons a as ih =>
      cases A : certifiedFirst8 a with
      | none => simp [List.mapM_cons,A] at E
      | some p =>
        cases B : as.mapM certifiedFirst8 with
        | none => simp [List.mapM_cons,A,B] at E
        | some qs =>
          have J : p::qs=ps := by simpa [List.mapM_cons,A,B] using E
          subst ps
          simp [scan,certifiedFirst8_sound a p A,ih _ B]
  have V := L _ _ H
  rw [matrices,scan_map_eq] at V
  exact V

theorem certifiedSweep8_complete (G : Corridors (Fin h) (Fin c)) (k : ℕ)
    (N : ¬BandSymbolicFeasible G k) : ∃ ps,certifiedSweep8 G k=some ps := by
  apply Exists.imp (fun ps (A : _ ∧ _ ∧ _) => A.1)
    (checked_mapM certifiedFirst8 (matrices G k) ?_)
  intro A R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
  have W := boxMatrix_scoped (m:=k) s
  have B : BoundedRelaxation (boxMatrix k s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix k s) xs=true := fun E =>
    N ((matrices_exact G k).mp ⟨boxMatrix k s,R,E⟩)
  obtain ⟨p,P⟩ := (certifiedFirst8_exact _ W B).mpr K
  exact ⟨p,P,certifiedFirst8_sound _ _ P⟩

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix Refute

def synthesizeCertifiedLower8 (A : RawInput) (k : ℕ) : Option (List Proof) :=
  if H : 0<A.names.size then certifiedSweep8 (A.compactAuto H).net k else none

theorem synthesizeCertifiedLower8_checked (A : RawInput) (k : ℕ) (ps : List Proof)
    (H : synthesizeCertifiedLower8 A k=some ps) : fastRefute A k ps=true := by
  unfold synthesizeCertifiedLower8 at H
  split at H
  · rename_i W
    simpa only [fastRefute,dif_pos W] using certifiedSweep8_sound _ _ _ H
  · contradiction

theorem synthesizeCertifiedLower8_exact (A : RawInput) (k : ℕ) :
    (∃ ps,synthesizeCertifiedLower8 A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (synthesizeCertifiedLower8_checked A k ps H)
  · intro N
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact N ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    obtain ⟨ps,P⟩ := certifiedSweep8_complete (A.compactAuto H).net k
      (fun E=>N ((raw_symbolic A k H).mp E))
    exact ⟨ps,by simp [synthesizeCertifiedLower8,H,P]⟩

#print axioms synthesizeCertifiedLower8_exact
end BurningVerified.Named
