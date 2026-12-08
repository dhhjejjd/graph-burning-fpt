import CorridorHistory

namespace BurningVerified.HistoryIO
open Lean Corridors ReplayJson
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

/-- [0,a] is a marker. [1,e,x] is a *strictly interior* coordinate. -/
def wireVertex : G.Vertex → List ℕ
  | .inl a => [0,a.val]
  | .inr ⟨e,i⟩ => [1,e.val,i.val+1]

def readWire : List ℕ → Option G.Vertex
  | [0,a] => if H : a<h then some (.inl ⟨a,H⟩) else none
  | [1,e,x] =>
    if E : e<c then
      let e' : Fin c := ⟨e,E⟩
      if X : 0<x ∧ x<G.len e' then some (G.site e' x) else none
    else none
  | _ => none

theorem readWire_wireVertex (v : G.Vertex) :
    readWire G (wireVertex G v)=some v := by
  cases v with
  | inl a => simp [readWire,wireVertex,a.isLt]
  | inr v =>
    obtain ⟨e,i⟩ := v
    have I := i.isLt
    have L : 0 < i.val+1 ∧ i.val+1 < G.len e := by omega
    simp [readWire,wireVertex,e.isLt,L,G.site_inner e i]

def readSeq (J : Json) : Except String (List G.Vertex) := do
  let arr ← J.getArr?
  arr.toList.mapM fun rec => do
    let nums ← (← rec.getArr?).toList.mapM Json.getNat?
    fromOpt "invalid marker or strictly interior coordinate" (readWire G nums)

def wireSeq (vs : List G.Vertex) : Json :=
  Json.arr (vs.toArray.map fun v => Json.arr ((wireVertex G v).toArray.map fun n => toJson n))

/-- Do not expand an unbounded binary-encoded corridor automatically. -/
def expandChecked (P : ReplayJson.Problem) (limit : ℕ) :
    Except String (List (graphOf P.es).Vertex) :=
  let C := graphOf P.es
  if limit < C.numberVertices then
    .error "expansion limit exceeded; the compact cover can still be verified"
  else if P.accept then
    .ok (C.generateFrom P.m (C.planFrom P.m (.inl P.mark0) (C.records P.ss P.blocks)))
  else .error "invalid compact cover"

theorem expandChecked_exact (P : ReplayJson.Problem) (limit : ℕ) :
    (∃ seq, expandChecked P limit=.ok seq) ↔
      (graphOf P.es).numberVertices≤limit ∧ P.accept=true := by
  by_cases H : limit<(graphOf P.es).numberVertices
  · have J : ¬(graphOf P.es).numberVertices≤limit := by omega
    simp [expandChecked,H,J]
  · have J : (graphOf P.es).numberVertices≤limit := by omega
    by_cases A : P.accept=true <;> simp [expandChecked,H,J,A]

theorem expandChecked_valid (P : ReplayJson.Problem) (limit : ℕ)
    (seq : List (graphOf P.es).Vertex) (H : expandChecked P limit=.ok seq) :
    (graphOf P.es).checkHistory P.m seq=true ∧
      seq.length≤min P.m (graphOf P.es).numberVertices := by
  have A := (expandChecked_exact P limit).mp ⟨seq,H⟩
  simp only [expandChecked,if_neg (Nat.not_lt.mpr A.1),if_pos A.2,Except.ok.injEq] at H
  subst seq
  have V := A.2
  change (ReplayInput.verify (graphOf P.es) P.m P.ss P.blocks).isSome=true at V
  cases T : ReplayInput.verify (graphOf P.es) P.m P.ss P.blocks with
  | none => simp [T] at V
  | some cert =>
    have C := (graphOf P.es).recovery_covers
      ((graphOf P.es).records_recover (.inl P.mark0) cert.proof)
    exact ⟨(graphOf P.es).generateFrom_ok _ _ C,(graphOf P.es).generateFrom_length _ _ C⟩

#print axioms expandChecked_exact
#print axioms expandChecked_valid
end BurningVerified.HistoryIO
