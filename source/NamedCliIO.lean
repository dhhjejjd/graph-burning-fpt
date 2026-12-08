import NamedFallback

namespace BurningVerified.Named
open Lean Corridors ReplayJson HistoryIO

def namesJson (ss : List String) : Json := Json.arr (ss.toArray.map Json.str)
def parseNames (J : Json) : Except String (List String) := do
  (← J.getArr?).toList.mapM Json.getStr?

theorem parseNames_namesJson (ns : List String) : parseNames (namesJson ns) = .ok ns := by
  simp only [parseNames,namesJson,Json.getArr?,Pure.pure,Bind.bind,Except.pure,Except.bind,
    Array.toList_map,List.toList_toArray]
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    simp only [List.map_cons,List.mapM_cons,Json.getStr?,ih]
    rfl

def checkOriginalText (raw seq : String) : Bool :=
  match readRawText raw, Json.parse seq >>= parseNames with
  | .ok A,.ok ns => A.checkNames ns
  | _,_ => false

theorem checkOriginalText_sound (raw seq : String) (H : checkOriginalText raw seq=true) :
    ∃ A ns ss, readRawText raw=.ok A ∧ (Json.parse seq >>= parseNames)=.ok ns ∧
      A.readNames ns=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  unfold checkOriginalText at H
  split at H
  · rename_i A ns R S
    obtain ⟨ss,V,P⟩ := (A.checkNames_exact ns).mp H
    exact ⟨A,ns,ss,R,S,V,P⟩
  · contradiction

theorem Compression.output_valid {A : RawInput} (C : Compression A)
    (M : ModelCert) (limit : ℕ) (ns : List String) (H : C.modelHistory M limit=.ok ns) :
    ∃ ss, (parseNames (namesJson ns) >>= A.readNames)=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  rw [parseNames_namesJson]
  exact (A.checkNames_exact ns).mp (C.modelHistory_valid M limit ns H)

def graphJson (P : GraphInput) : Json :=
  Json.mkObj [("h",toJson P.h),("m",toJson P.m),("edges",Json.arr
    ((List.finRange P.c).map (fun i => toJson [(P.es i).a.val,(P.es i).b.val,(P.es i).n])).toArray)]

def compressionJson {A : RawInput} (C : Compression A) : Json :=
  Json.mkObj [("graph",graphJson C.compact),
    ("positions",wireSeq C.compact.net ((List.finRange A.names.size).map C.f))]

#print axioms checkOriginalText_sound
#print axioms Compression.output_valid
end BurningVerified.Named
