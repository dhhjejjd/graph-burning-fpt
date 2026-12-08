import ThinRunWire

namespace BurningVerified.Named
open Symbolic HistoryIO Lean Corridors

def Compression.thinRunHistory {A : RawInput} (C : Compression A) (M : ModelCert) (limit : ℕ) :
    Except String (List String) :=
  match Thin.expandRunModel C.compact M limit with
  | .error msg => .error msg
  | .ok xs =>
    match restore C.compact.net C.f xs with
    | none => .error "internal inverse position error"
    | some ss => .ok (ss.map fun i => A.names[i])

theorem Compression.thinRunHistory_valid {A : RawInput} (C : Compression A)
    (M : ModelCert) (limit : ℕ) (ns : List String)
    (R : C.thinRunHistory M limit=.ok ns) : A.checkNames ns=true := by
  unfold Compression.thinRunHistory at R
  cases X : Thin.expandRunModel C.compact M limit with
  | error err => simp [X] at R
  | ok xs =>
    cases S : restore C.compact.net C.f xs with
    | none => simp [X,S] at R
    | some ss =>
      simp [X,S] at R
      subst ns
      have T := (restore_transport C.compact.net A.arcs C.f C.iso xs ss S C.compact.m).mpr
        (Thin.expandRunModel_history C.compact M limit xs X).1
      rw [C.budget] at T
      change (match A.readNames (ss.map (fun i => A.names[i])) with
        | .error _ => false
        | .ok ys => checkRaw A.arcs A.m ys) = true
      rw [A.readNames_roundtrip ss]
      exact T

theorem Compression.thinRunHistory_exact {A : RawInput} (C : Compression A) (M : ModelCert)
    (limit : ℕ) : (∃ ns, C.thinRunHistory M limit=.ok ns) ↔
    C.compact.net.numberVertices≤limit ∧
      ∃ D, Thin.decode C.compact.net C.compact.m M.branch M.values=some D := by
  rw [← Thin.expandRunModel_exact C.compact M limit]
  constructor
  · rintro ⟨ns,H⟩
    cases X : Thin.expandRunModel C.compact M limit with
    | error err => simp [Compression.thinRunHistory,X] at H
    | ok xs => exact ⟨xs,rfl⟩
  · rintro ⟨xs,H⟩
    refine ⟨((xs.map (checkedEquiv C.compact.net A.arcs C.f C.iso).symm).map
      (fun i => A.names[i])),?_⟩
    simp only [Compression.thinRunHistory,H]
    rw [restore_eq C.compact.net A.arcs C.f C.iso]

def RawInput.fireThinRuns (A : RawInput) (M : ModelCert) (limit : ℕ) : Except String (List String) :=
  if H : 0<A.names.size then (stageCompression (A.compress H)).thinRunHistory M limit
  else if M.branch=0 ∧ M.values=[] then .ok [] else .error "integer model rejected"

theorem RawInput.fireThinRuns_valid (A : RawInput) (M : ModelCert) (limit : ℕ) (ns : List String)
    (R : A.fireThinRuns M limit=.ok ns) : A.checkNames ns=true := by
  unfold RawInput.fireThinRuns at R
  split at R
  · exact Compression.thinRunHistory_valid _ M limit ns R
  · rename_i N
    split at R
    · obtain rfl := Except.ok.inj R
      have Z : A.names.size=0 := by omega
      exact checkEmpty_sound A (by simp [checkEmpty,Array.isEmpty,Z])
    · contradiction

theorem RawInput.fireThinRuns_exact (A : RawInput) (M : ModelCert) (limit : ℕ) :
    (∃ ns,A.fireThinRuns M limit=.ok ns) ↔
    A.names.size≤limit ∧
      ∃ F,A.thinMatrices[M.branch]?=some F ∧ check F M.values=true := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.fireThinRuns,dif_pos H,stageCompression_eq,RawInput.thinMatrices]
    have E := Compression.thinRunHistory_exact (A.compress H) M limit
    rw [E]
    change (A.compactAuto H).net.numberVertices≤limit ∧
      (∃ D,Thin.decode (A.compactAuto H).net A.m M.branch M.values=some D) ↔ _
    rw [A.thinVertexCount H,Thin.decode_exists_iff]
  · have Z : A.names.size=0 := by omega
    rw [RawInput.fireThinRuns,dif_neg H,RawInput.thinMatrices,dif_neg H]
    by_cases J : M.branch=0
    · cases M.values <;> simp [Z,J,check]
    · simp [Z,J]

def thinRunFireText (raw model : String) (limit : ℕ) : Except String Json :=
  match readRawText raw with
  | .error e => .error e
  | .ok A =>
    match Compact.IO.parseCertText model with
    | .error e => .error e
    | .ok M =>
      match A.fireThinRuns M limit with
      | .error e => .error e
      | .ok ns => .ok (namesJson ns)

theorem thinRunFireText_sound (raw model : String) (limit : ℕ) {J : Json}
    (H : thinRunFireText raw model limit=.ok J) :
    ∃ A M ss, readRawText raw=.ok A ∧ Compact.IO.parseCertText model=.ok M ∧
      (parseNames J >>= A.readNames)=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  unfold thinRunFireText at H
  split at H
  · contradiction
  · rename_i A R
    split at H
    · contradiction
    · rename_i M P
      split at H
      · contradiction
      · rename_i ns X
        obtain rfl := Except.ok.inj H
        obtain ⟨ss,E,V⟩ := (A.checkNames_exact ns).mp (A.fireThinRuns_valid M limit ns X)
        refine ⟨A,M,ss,R,P,?_,V⟩
        rwa [parseNames_namesJson]

#print axioms RawInput.fireThinRuns_exact
#print axioms thinRunFireText_sound
end BurningVerified.Named

namespace BurningVerified.Named
open Symbolic HistoryIO Lean Corridors ReplayJson

def writeRawRun {A : RawInput} (C : Compression A) (Q : RunModelPlan C.compact) : Json :=
  Json.mkObj [("compression",compressionJson C),("plan",writeRunDoc Q)]

/-- Use the checked compression captured from the original input. Verify
    the supplied header against it, and independently verify the intervals. -/
def checkRawRun {A : RawInput} (C : Compression A) (j : Json) : Except String (RunModelPlan C.compact) :=
  match j.getObjVal? "compression",j.getObjVal? "plan" with
  | .ok header,.ok plan =>
    if header.compress=(compressionJson C).compress then Thin.verifyThinRunDoc C.compact plan
    else .error "compression does not match the original input"
  | _,_ => .error "invalid original-graph interval document"

theorem checkRawRun_complete {A : RawInput} (C : Compression A) (M : ModelCert)
    (Q : RunModelPlan C.compact) (H : Thin.prepareRunModel C.compact M=.ok Q) :
    checkRawRun C (writeRawRun C Q)=.ok Q := by
  have X : (writeRawRun C Q).getObjVal? "compression"=.ok (compressionJson C) := rfl
  have Y : (writeRawRun C Q).getObjVal? "plan"=.ok (writeRunDoc Q) := rfl
  simp [checkRawRun,X,Y,Thin.prepared_verified C.compact M Q H]

theorem checkRawRun_sound {A : RawInput} (C : Compression A) (j : Json) (Q : RunModelPlan C.compact)
    (_H : checkRawRun C j=.ok Q) :
    ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  let I := checkedEquiv C.compact.net A.arcs C.f C.iso
  have E (x y : C.compact.net.Vertex) :
      C.compact.net.Edge x y ↔ A.edge (I.symm x) (I.symm y) := by
    have F := ((isoCheck_iff C.compact.net A.arcs C.f).mp C.iso).2 (I.symm x) (I.symm y)
    change A.edge (I.symm x) (I.symm y)↔C.compact.net.Edge (I (I.symm x)) (I (I.symm y)) at F
    simpa using F.symm
  rw [← C.budget]
  exact (burns_iff_equiv I.symm E C.compact.m).mp (legal_of_cover Q.plan Q.covers)

#print axioms checkRawRun_complete
#print axioms checkRawRun_sound
end BurningVerified.Named
