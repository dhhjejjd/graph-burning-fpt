import ThinReplay
import NamedAutoText

namespace BurningVerified.Named
open Lean HistoryIO Symbolic

/-- Optional production entry point. Raw graphs are compressed by the
    already checked canonical corridor algorithm, not by the matrix solver. -/
def RawInput.thinMatrices (A : RawInput) : List Numbered :=
  if H : 0<A.names.size then Thin.emit (A.compactAuto H).net A.m
  else [⟨0,[]⟩]

theorem RawInput.thin_matrices_iff (A : RawInput) :
    (∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v) ↔
      ∃ (j : ℕ) (model : List ℤ), ∃ F,A.thinMatrices[j]?=some F ∧ check F model=true := by
  by_cases H : 0<A.names.size
  · rw [RawInput.thinMatrices,dif_pos H]
    have E := burns_iff_equiv (A.autoEquiv H) (A.autoEquiv_edges H) A.m
    exact E.symm.trans (Thin.corridor_matrix_iff (A.compactAuto H).net (.mark (A.compactAuto H).mark0))
  · constructor
    · intro _
      exact ⟨0,[],⟨0,[]⟩,by simp [RawInput.thinMatrices,H],rfl⟩
    · intro _
      have Z : A.names.size=0 := by omega
      exact ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast Z v)⟩

def Compression.thinHistory {A : RawInput} (C : Compression A) (M : ModelCert)
    (limit : ℕ) : Except String (List String) :=
  match Thin.expand C.compact M limit with
  | .error msg => .error msg
  | .ok xs =>
    match restore C.compact.net C.f xs with
    | none => .error "internal inverse position error"
    | some ss => .ok (ss.map (fun i => A.names[i]))

theorem Compression.thinHistory_valid {A : RawInput} (C : Compression A)
    (M : ModelCert) (limit : ℕ) (ns : List String)
    (R : C.thinHistory M limit=.ok ns) : A.checkNames ns = true := by
  unfold Compression.thinHistory at R
  cases X : Thin.expand C.compact M limit with
  | error err => simp [X] at R
  | ok xs =>
    cases S : restore C.compact.net C.f xs with
    | none => simp [X,S] at R
    | some ss =>
      simp [X,S] at R
      subst ns
      have T := (restore_transport C.compact.net A.arcs C.f C.iso xs ss S C.compact.m).mpr
        (Thin.expand_valid C.compact M limit xs X).1
      rw [C.budget] at T
      change (match A.readNames (ss.map (fun i => A.names[i])) with
        | .error _ => false
        | .ok ys => checkRaw A.arcs A.m ys) = true
      rw [A.readNames_roundtrip ss]
      exact T

theorem Compression.thinHistory_exact {A : RawInput} (C : Compression A) (M : ModelCert)
    (limit : ℕ) : (∃ ns, C.thinHistory M limit=.ok ns) ↔
    C.compact.net.numberVertices≤limit ∧ C.compact.m≤limit ∧
      ∃ D, Thin.decode C.compact.net C.compact.m M.branch M.values=some D := by
  rw [← Thin.expand_exact C.compact M limit]
  constructor
  · rintro ⟨ns,H⟩
    cases X : Thin.expand C.compact M limit with
    | error err => simp [Compression.thinHistory,X] at H
    | ok xs => exact ⟨xs,rfl⟩
  · rintro ⟨xs,H⟩
    refine ⟨((xs.map (checkedEquiv C.compact.net A.arcs C.f C.iso).symm).map
      (fun i => A.names[i])),?_⟩
    simp only [Compression.thinHistory,H]
    rw [restore_eq C.compact.net A.arcs C.f C.iso]

def RawInput.fireThin (A : RawInput) (M : ModelCert) (limit : ℕ) : Except String (List String) :=
  if H : 0<A.names.size then (A.compress H).thinHistory M limit
  else if M.branch=0 ∧ M.values=[] then .ok [] else .error "integer model rejected"

theorem RawInput.fireThin_valid (A : RawInput) (M : ModelCert) (limit : ℕ) (ns : List String)
    (R : A.fireThin M limit=.ok ns) : A.checkNames ns=true := by
  unfold RawInput.fireThin at R
  split at R
  · exact Compression.thinHistory_valid _ M limit ns R
  · rename_i N
    split at R
    · injection R with E
      subst ns
      have Z : A.names.size=0 := by omega
      exact checkEmpty_sound A (by simp [checkEmpty,Array.isEmpty,Z])
    · contradiction

#print axioms RawInput.thin_matrices_iff
#print axioms Compression.thinHistory_exact
#print axioms RawInput.fireThin_valid
end BurningVerified.Named
