import RunEndToEnd
import NamedBudget

namespace BurningVerified.Named
open HistoryIO HistoryEngine Corridors

/-- Restore a history through the checked inverse position map, using only
    actual original vertex positions, never radius enumeration. -/
def Compression.runIndices {A : RawInput} (C : Compression A) (Q : RunModelPlan C.compact) :
    List (Fin A.names.size) :=
  let xs := C.compact.net.generateFrom C.compact.m Q.plan
  (restore C.compact.net C.f xs).get (by rw [restore_eq C.compact.net A.arcs C.f C.iso xs]; rfl)

theorem Compression.runIndices_ok {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) : checkRaw A.arcs A.m (C.runIndices Q)=true := by
  let xs := C.compact.net.generateFrom C.compact.m Q.plan
  have R := restore_eq C.compact.net A.arcs C.f C.iso xs
  have U : C.runIndices Q=xs.map (checkedEquiv C.compact.net A.arcs C.f C.iso).symm := by
    unfold Compression.runIndices
    rw [Option.get_eq_getD (fallback:=[]),R]
    rfl
  rw [← C.budget]
  exact (restore_transport C.compact.net A.arcs C.f C.iso xs (C.runIndices Q)
    (U.symm ▸ R) C.compact.m).mpr (C.compact.net.generateFrom_ok _ _ Q.covers)

theorem Compression.runIndices_length {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) : (C.runIndices Q).length≤min A.m A.names.size := by
  have F := (checkRaw_iff _ _ _).mp (C.runIndices_ok Q)
  exact Nat.le_min.mpr ⟨F.1,by
    have T := legal_length_le F.2.1 (List.finRange A.names.size) (by simp)
    simpa using T⟩

def Compression.runNames {A : RawInput} (C : Compression A) (Q : RunModelPlan C.compact) :
    List String := (C.runIndices Q).map (fun i => A.names[i])

theorem Compression.runNames_valid {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) : A.checkNames (C.runNames Q)=true := by
  unfold RawInput.checkNames Compression.runNames
  rw [A.readNames_roundtrip]
  exact C.runIndices_ok Q

theorem Compression.runPlan_burns {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) : burns A A.m := by
  let e := checkedEquiv C.compact.net A.arcs C.f C.iso
  have E := (isoCheck_iff C.compact.net A.arcs C.f).mp C.iso
  have T := burns_iff_equiv e E.2 A.m
  have R := legal_of_cover Q.plan Q.covers
  rw [C.budget] at R
  exact T.mpr R

/-- Original-vertex center lookup that does not restore an explicit history. -/
def Compression.runCenterName {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) (q : ℕ) : Option String :=
  (restoreVertex C.compact.net C.f (Q.center q)).map (fun i => A.names[i])

theorem Compression.runCenterName_total {A : RawInput} (C : Compression A)
    (Q : RunModelPlan C.compact) (q : ℕ) :
    ∃ i : Fin A.names.size,
      C.runCenterName Q q=some A.names[i] ∧ C.f i=Q.center q := by
  let e := checkedEquiv C.compact.net A.arcs C.f C.iso
  refine ⟨e.symm (Q.center q),?_,e.apply_symm_apply _⟩
  rw [runCenterName,restoreVertex_eq C.compact.net A.arcs C.f C.iso]
  rfl

def Compression.runModelNames {A : RawInput} (C : Compression A) (M : ModelCert) :
    Except String (List String) :=
  (prepareRunModel C.compact M).map C.runNames

theorem Compression.runModelNames_exact {A : RawInput} (C : Compression A) (M : ModelCert) :
    (∃ ns, C.runModelNames M=.ok ns) ↔ C.compact.accept M=true := by
  rw [← decoded_model_iff,← prepareRunModel_exact]
  unfold runModelNames
  cases X : prepareRunModel C.compact M <;> simp [Except.map]

theorem Compression.runModelNames_valid {A : RawInput} (C : Compression A) (M : ModelCert)
    (ns : List String) (H : C.runModelNames M=.ok ns) : A.checkNames ns=true := by
  unfold runModelNames at H
  cases E : prepareRunModel C.compact M with
  | error _ => simp [E,Except.map] at H
  | ok Q =>
    rw [E] at H
    obtain rfl := Except.ok.inj H
    exact C.runNames_valid Q

#print axioms Compression.runPlan_burns
#print axioms Compression.runCenterName_total
#print axioms Compression.runModelNames_exact
#print axioms Compression.runModelNames_valid

def runModelFromText (raw model : String) : Except String (List String) := do
  let A ← readRawText raw
  if H : 0<A.names.size then
    let M ← Symbolic.Compact.IO.parseCertText model
    (A.compress H).runModelNames M
  else pure []

theorem runModelFromText_sound (raw model : String) (ns : List String)
    (E : runModelFromText raw model=.ok ns) :
    ∃ A, readRawText raw=.ok A ∧ A.checkNames ns=true := by
  unfold runModelFromText at E
  cases R : readRawText raw with
  | error s => simp [R,Bind.bind,Except.bind] at E
  | ok A =>
    simp only [R,Bind.bind,Except.bind] at E
    by_cases H : 0<A.names.size
    · rw [dif_pos H] at E
      cases S : Symbolic.Compact.IO.parseCertText model with
      | error x => simp [S] at E
      | ok M =>
        rw [S] at E
        exact ⟨A,rfl,(A.compress H).runModelNames_valid M ns E⟩
    · rw [dif_neg H] at E
      obtain rfl := Except.ok.inj E
      have Z : A.names.size=0 := by omega
      exact ⟨A,rfl,checkEmpty_sound A (by simp [checkEmpty,Array.isEmpty,Z])⟩

#print axioms runModelFromText_sound
end BurningVerified.Named
