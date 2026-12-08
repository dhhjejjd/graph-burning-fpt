import NamedTransport
import MultiModel

namespace BurningVerified.Named
open Lean Corridors ReplayJson HistoryIO
open Symbolic.Compact

def uniqueNames (B : Array String) : Bool :=
  allFinTest B.size (fun a => allFinTest B.size (fun b =>
    decide (B[a] = B[b]) == decide (a = b)))

theorem uniqueNames_iff (B : Array String) : uniqueNames B=true ↔
    Function.Injective (fun a : Fin B.size => B[a]) := by
  simp only [uniqueNames,allFinTest_iff]
  constructor
  · intro H a b E
    simpa [E] using H a b
  · intro H a b
    have E : (B[a] = B[b]) ↔ a = b := ⟨fun h => H h,congrArg (fun a : Fin B.size => B[a])⟩
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact E

def lookupName (B : Array String) (s : String) : Option (Fin B.size) :=
  (List.finRange B.size).find? (fun a => decide (B[a]=s))

theorem lookupName_own (B : Array String) (H : uniqueNames B=true)
    (a : Fin B.size) : lookupName B B[a] = some a := by
  unfold lookupName
  have A : (List.finRange B.size).find? (fun x : Fin B.size => decide (B[x]=B[a])) |>.isSome := by
    exact List.find?_isSome.mpr ⟨a,by simp,by simp⟩
  obtain ⟨b,E⟩ := Option.isSome_iff_exists.mp A
  rw [E]
  have Q : decide (B[b] = B[a]) = true := List.find?_some (p := fun x : Fin B.size => decide (B[x] = B[a])) E
  exact congrArg some ((uniqueNames_iff B).mp H (of_decide_eq_true Q))

def readArc (B : Array String) (J : Json) : Except String (Fin B.size × Fin B.size) := do
  let A ← J.getArr?
  if A.size != 2 then throw "edge must have exactly two labels"
  let u ← (← arrayAt A 0).getStr?
  let v ← (← arrayAt A 1).getStr?
  let a ← fromOpt "unknown endpoint" (lookupName B u)
  let b ← fromOpt "unknown endpoint" (lookupName B v)
  if a = b then throw "self edge"
  pure (a,b)

structure RawInput where
  names : Array String
  unique : uniqueNames names=true
  arcs : List (Fin names.size × Fin names.size)
  loopFree : arcs.all (fun p => decide (p.1 ≠ p.2)) = true
  m : ℕ

def RawInput.edge (A : RawInput) := rawEdge A.arcs

theorem RawInput.symm (A : RawInput) : Std.Symm A.edge := ⟨by
  intro a b H
  simp only [RawInput.edge,rawEdge,HistoryEngine.arcBool,List.any_eq_true,decide_eq_true_eq] at H ⊢
  obtain ⟨p,P,Z⟩ := H
  exact ⟨p,P,Z.symm⟩⟩

theorem RawInput.irrefl (A : RawInput) (a : Fin A.names.size) : ¬A.edge a a := by
  simp only [RawInput.edge,rawEdge,HistoryEngine.arcBool,List.any_eq_true,decide_eq_true_eq,or_self]
  rintro ⟨p,P,F,G⟩
  exact (of_decide_eq_true (List.all_eq_true.mp A.loopFree _ P)) (F.trans G.symm)

def readRaw (J : Json) : Except String RawInput := do
  let names ← (← arrKey J "vertices").mapM Json.getStr?
  if H : uniqueNames names=true then
    let arcs ← (← arrKey J "edges").toList.mapM (readArc names)
    if L : arcs.all (fun p => decide (p.1 ≠ p.2)) = true then
      pure ⟨names,H,arcs,L,← natKey J "m"⟩
    else throw "self edge"
  else throw "duplicate vertex label"

def readRawText (s : String) : Except String RawInput := Json.parse s >>= readRaw

structure Compression (A : RawInput) where
  compact : GraphInput
  budget : compact.m=A.m
  f : Fin A.names.size → compact.net.Vertex
  iso : isoCheck compact.net A.arcs f=true

/-- The supplied position table is untrusted. Guard the expansion with the
    original vertex count before enumerating any corridor interiors. -/
def readCompression (A : RawInput) (J : Json) : Except String (Compression A) := do
  let P ← Symbolic.Compact.IO.parseInput (← J.getObjVal? "graph")
  if B : P.m=A.m then
    if P.net.numberVertices != A.names.size then throw "expanded vertex count differs"
    let ls ← readSeq P.net (← J.getObjVal? "positions")
    if L : ls.length=A.names.size then
      let f := fun a : Fin A.names.size => ls.get ⟨a.val,by simpa only [L] using a.isLt⟩
      if H : isoCheck P.net A.arcs f=true then pure ⟨P,B,f,H⟩
      else throw "position table does not preserve and reflect adjacency bijectively"
    else throw "position table length differs"
  else throw "budget differs"

theorem Compression.model_iff {A : RawInput} (C : Compression A) :
    (∃ M, C.compact.accept M=true) ↔
      ∃ t≤A.m, ∃ hs, Legal A.edge t hs ∧ ∀ v, Burned A.edge t hs v := by
  rw [C.compact.checked_iff]
  have T := burns_iff_equiv (checkedEquiv C.compact.net A.arcs C.f C.iso)
    ((isoCheck_iff C.compact.net A.arcs C.f).mp C.iso).2 A.m
  rw [C.budget]
  exact T.symm

def RawInput.readNames (A : RawInput) (ns : List String) :
    Except String (List (Fin A.names.size)) :=
  ns.mapM (fun s => fromOpt "unknown firing label" (lookupName A.names s))

theorem RawInput.readNames_roundtrip (A : RawInput) (ss : List (Fin A.names.size)) :
    A.readNames (ss.map (fun i => A.names[i])) = .ok ss := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    unfold RawInput.readNames at *
    simp only [List.map_cons,List.mapM_cons,lookupName_own _ A.unique,ih]
    rfl

def RawInput.checkNames (A : RawInput) (ns : List String) : Bool :=
  match A.readNames ns with
  | .error _ => false
  | .ok xs => checkRaw A.arcs A.m xs

theorem RawInput.checkNames_exact (A : RawInput) (ns : List String) :
    A.checkNames ns=true ↔
    ∃ ss, A.readNames ns = .ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  cases E : A.readNames ns with
  | error s => simp [RawInput.checkNames,E]
  | ok xs => simp [RawInput.checkNames,E,checkRaw_iff,RawInput.edge]

def Compression.modelHistory {A : RawInput} (C : Compression A) (M : ModelCert) (limit : ℕ) :
    Except String (List String) :=
  match expandAnyModel C.compact M limit with
  | .error msg => .error msg
  | .ok xs =>
    match restore C.compact.net C.f xs with
    | none => .error "internal inverse position error"
    | some ss => .ok (ss.map (fun i => A.names[i]))

theorem Compression.modelHistory_valid {A : RawInput} (C : Compression A) (M : ModelCert)
    (limit : ℕ) (ns : List String) (R : C.modelHistory M limit=.ok ns) :
    A.checkNames ns = true := by
  unfold Compression.modelHistory at R
  cases X : expandAnyModel C.compact M limit with
  | error err => simp [X] at R
  | ok xs =>
    cases S : restore C.compact.net C.f xs with
    | none => simp [X,S] at R
    | some ss =>
      simp [X,S] at R
      subst ns
      have T := (restore_transport C.compact.net A.arcs C.f C.iso xs ss S C.compact.m).mpr
        (expandAnyModel_valid C.compact M limit xs X).1
      rw [C.budget] at T
      change (match A.readNames (ss.map (fun i => A.names[i])) with
        | .error _ => false
        | .ok ys => checkRaw A.arcs A.m ys) = true
      rw [A.readNames_roundtrip ss]
      exact T

theorem Compression.modelHistory_exact {A : RawInput} (C : Compression A) (M : ModelCert)
    (limit : ℕ) : (∃ ns, C.modelHistory M limit=.ok ns) ↔
    C.compact.net.numberVertices≤limit ∧
      ∃ D, decode C.compact.net A.m M.branch M.values=some D ∧
        (D.1.cut=C.compact.c ∨ A.m≤limit) := by
  rw [← C.budget,← expandAnyModel_exact C.compact M limit]
  constructor
  · rintro ⟨ns,R⟩
    cases X : expandAnyModel C.compact M limit with
    | error err => simp [Compression.modelHistory,X] at R
    | ok xs => exact ⟨xs,rfl⟩
  · rintro ⟨xs,X⟩
    refine ⟨((xs.map (checkedEquiv C.compact.net A.arcs C.f C.iso).symm).map (fun i => A.names[i])),?_⟩
    rw [Compression.modelHistory,X]
    change (match restore C.compact.net C.f xs with
      | none => Except.error "internal inverse position error"
      | some ss => Except.ok (ss.map (fun i => A.names[i]))) = _
    rw [restore_eq C.compact.net A.arcs C.f C.iso]

def checkEmpty (A : RawInput) : Bool := A.names.isEmpty

theorem checkEmpty_sound (A : RawInput) (H : checkEmpty A=true) : A.checkNames []=true := by
  have Z : A.names.size=0 := by simpa [checkEmpty,Array.isEmpty] using H
  apply (A.checkNames_exact []).mpr
  refine ⟨[],rfl,by simp,Legal.empty,?_⟩
  intro v
  exact Fin.elim0 (Fin.cast Z v)

#print axioms RawInput.irrefl
#print axioms Compression.model_iff
#print axioms Compression.modelHistory_valid
#print axioms Compression.modelHistory_exact
#print axioms checkEmpty_sound
end BurningVerified.Named
