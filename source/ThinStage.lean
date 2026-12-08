import ThinRawBounds

namespace BurningVerified.Symbolic.Thin
open HistoryIO

/-- Materialize edge metadata, not expanded graph vertices. This is
    particularly useful when the input uses the executable raw collapse. -/
def stage (P : GraphInput) : GraphInput :=
  let data := Vector.ofFn P.es
  {P with es := fun i => data[i]}

@[simp] theorem stage_eq (P : GraphInput) : stage P=P := by
  cases P with
  | mk h c es mark m =>
    have E : (fun i : Fin c => (Vector.ofFn es)[i])=es := by
      funext i
      simp
    change (⟨h,c,(fun i => (Vector.ofFn es)[i]),mark,m⟩ : GraphInput)=⟨h,c,es,mark,m⟩
    rw [E]

end BurningVerified.Symbolic.Thin

namespace BurningVerified.Named
open Symbolic HistoryIO

def rebaseCompression {A : RawInput} (C : Compression A) (P : GraphInput)
    (E : C.compact=P) : Compression A where
  compact := P
  budget := E ▸ C.budget
  f := fun i => cast (congrArg (fun X : GraphInput => X.net.Vertex) E) (C.f i)
  iso := by
    cases E
    exact C.iso

theorem rebaseCompression_eq {A : RawInput} (C : Compression A) (P : GraphInput)
    (E : C.compact=P) : rebaseCompression C P E=C := by
  cases E
  cases C
  rfl

def stageCompression {A : RawInput} (C : Compression A) : Compression A :=
  rebaseCompression C (Thin.stage C.compact) (Thin.stage_eq C.compact).symm

@[simp] theorem stageCompression_eq {A : RawInput} (C : Compression A) : stageCompression C=C :=
  rebaseCompression_eq _ _ _

def RawInput.thinMatricesStaged (A : RawInput) : List Numbered :=
  if H : 0<A.names.size then Thin.emit (Thin.stage (A.compactAuto H)).net A.m
  else [⟨0,[]⟩]

@[simp] theorem RawInput.thinMatricesStaged_eq (A : RawInput) :
    A.thinMatricesStaged=A.thinMatrices := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.thinMatricesStaged,RawInput.thinMatrices,dif_pos H]
    rw [Thin.stage_eq]
  · simp [RawInput.thinMatricesStaged,RawInput.thinMatrices,H]

def RawInput.selectThinStaged (A : RawInput) (j : ℕ) : Option Numbered :=
  if H : 0<A.names.size then Thin.select (Thin.stage (A.compactAuto H)).net A.m j
  else if j=0 then some ⟨0,[]⟩ else none

@[simp] theorem RawInput.selectThinStaged_eq (A : RawInput) (j : ℕ) :
    A.selectThinStaged j=A.selectThin j := by
  by_cases H : 0<A.names.size
  · simp only [RawInput.selectThinStaged,RawInput.selectThin,dif_pos H]
    rw [Thin.stage_eq]
  · simp [RawInput.selectThinStaged,RawInput.selectThin,H]

def RawInput.fireThinStaged (A : RawInput) (M : ModelCert) (limit : ℕ) : Except String (List String) :=
  if H : 0<A.names.size then (stageCompression (A.compress H)).thinHistory M limit
  else if M.branch=0 ∧ M.values=[] then .ok [] else .error "integer model rejected"

@[simp] theorem RawInput.fireThinStaged_eq (A : RawInput) (M : ModelCert) (limit : ℕ) :
    A.fireThinStaged M limit=A.fireThin M limit := by simp [RawInput.fireThinStaged,RawInput.fireThin]

#print axioms RawInput.thinMatricesStaged_eq
#print axioms RawInput.selectThinStaged_eq
#print axioms RawInput.fireThinStaged_eq
end BurningVerified.Named
