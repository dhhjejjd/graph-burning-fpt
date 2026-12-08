import CertifiedRoute6
import GraphDimRefute
set_option maxHeartbeats 2500000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar Refute.Spatial
variable {h c : ℕ}

def certifiedSweep6 (G : Corridors (Fin h) (Fin c)) (k : ℕ) : Option (List Proof) :=
  (matrices G k).mapM certifiedFirst6

theorem certifiedSweep6_sound (G : Corridors (Fin h) (Fin c)) (k : ℕ) (ps : List Proof)
    (H : certifiedSweep6 G k=some ps) : refute G k ps=true := by
  have L (as : List Numbered) (ps : List Proof) (E : as.mapM certifiedFirst6=some ps) :
      scan id as ps=true := by
    induction as generalizing ps with
    | nil =>
      cases E
      rfl
    | cons a as ih =>
      cases A : certifiedFirst6 a with
      | none => simp [List.mapM_cons,A] at E
      | some p =>
        cases B : as.mapM certifiedFirst6 with
        | none => simp [List.mapM_cons,A,B] at E
        | some qs =>
          have J : p::qs=ps := by simpa [List.mapM_cons,A,B] using E
          subst ps
          simp [scan,certifiedFirst6_sound a p A,ih _ B]
  have V := L _ _ H
  rw [matrices,scan_map_eq] at V
  exact V

theorem certifiedSweep6_complete (G : Corridors (Fin h) (Fin c)) (k : ℕ)
    (N : ¬BandSymbolicFeasible G k) : ∃ ps,certifiedSweep6 G k=some ps := by
  apply Exists.imp (fun ps (A : _ ∧ _ ∧ _) => A.1)
    (checked_mapM certifiedFirst6 (matrices G k) ?_)
  intro A R
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp R
  have W := boxMatrix_scoped (m:=k) s
  have B : BoundedRelaxation (boxMatrix k s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix k s) xs=true := fun E =>
    N ((matrices_exact G k).mp ⟨boxMatrix k s,R,E⟩)
  obtain ⟨p,P⟩ := (certifiedFirst6_exact _ W B).mpr K
  exact ⟨p,P,certifiedFirst6_sound _ _ P⟩

end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix Refute

def synthesizeCertifiedLower6 (A : RawInput) (k : ℕ) : Option (List Proof) :=
  if H : 0<A.names.size then certifiedSweep6 (A.compactAuto H).net k else none

theorem synthesizeCertifiedLower6_checked (A : RawInput) (k : ℕ) (ps : List Proof)
    (H : synthesizeCertifiedLower6 A k=some ps) : fastRefute A k ps=true := by
  unfold synthesizeCertifiedLower6 at H
  split at H
  · rename_i W
    simpa only [fastRefute,dif_pos W] using certifiedSweep6_sound _ _ _ H
  · contradiction

theorem synthesizeCertifiedLower6_exact (A : RawInput) (k : ℕ) :
    (∃ ps,synthesizeCertifiedLower6 A k=some ps) ↔ ¬burns A k := by
  constructor
  · rintro ⟨ps,H⟩
    exact fastRefute_sound A k ps (synthesizeCertifiedLower6_checked A k ps H)
  · intro N
    have H : 0<A.names.size := by
      by_contra! Z
      have E : A.names.size=0 := by omega
      exact N ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
    obtain ⟨ps,P⟩ := certifiedSweep6_complete (A.compactAuto H).net k
      (fun E=>N ((raw_symbolic A k H).mp E))
    exact ⟨ps,by simp [synthesizeCertifiedLower6,H,P]⟩

#print axioms synthesizeCertifiedLower6_exact
end BurningVerified.Named
