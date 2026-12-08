import HistoryCliIO
import GrowModel

namespace BurningVerified.HistoryIO
open Lean Corridors ReplayJson
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

theorem json_nat_roundtrip (n : ℕ) : (toJson n).getNat? = .ok n := by
  change (Json.num ⟨Int.ofNat n,0⟩).getNat? = .ok n
  rfl

theorem json_nums_roundtrip (xs : List ℕ) :
    (xs.map toJson).mapM Json.getNat? = .ok xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.mapM_cons,json_nat_roundtrip,ih]
    rfl

theorem readSeq_wireSeq (vs : List G.Vertex) :
    readSeq G (wireSeq G vs) = .ok vs := by
  let row := fun v : G.Vertex => Json.arr ((wireVertex G v).toArray.map fun n => toJson n)
  let decode := fun v : Json => do
    let ns ← (← v.getArr?).toList.mapM Json.getNat?
    ReplayJson.fromOpt "invalid marker or strictly interior coordinate" (readWire G ns)
  have E (v : G.Vertex) : decode (row v) = .ok v := by
    change (do
      let ns ← (← (Json.arr ((wireVertex G v).toArray.map fun n => toJson n)).getArr?).toList.mapM Json.getNat?
      ReplayJson.fromOpt "invalid marker or strictly interior coordinate" (readWire G ns)) = _
    simp only [Json.getArr?,Pure.pure,Bind.bind,Except.pure,Except.bind,Array.toList_map,List.toList_toArray]
    change (do
      let ns ← ((wireVertex G v).map toJson).mapM Json.getNat?
      ReplayJson.fromOpt "invalid marker or strictly interior coordinate" (readWire G ns)) = _
    rw [json_nums_roundtrip]
    change ReplayJson.fromOpt _ (readWire G (wireVertex G v)) = _
    simp [readWire_wireVertex,ReplayJson.fromOpt]
  have A : (vs.map row).mapM decode = .ok vs := by
    induction vs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.mapM_cons,E,ih]; rfl
  simpa only [readSeq,wireSeq,Json.getArr?,Array.toList_map,List.toList_toArray, row,decode,
    Pure.pure,Bind.bind,Except.pure,Except.bind] using A

theorem expandModel_wire_accepted (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (H : expandModel P M limit=.ok seq) :
    checkWire P limit (wireSeq P.net seq)=true := by
  have R := (expandModel_exact P M limit).mp ⟨seq,H⟩
  unfold checkWire
  rw [if_neg (Nat.not_lt.mpr R.1), readSeq_wireSeq]
  exact (expandModel_valid P M limit seq H).1

def fromCoverInput (P : ReplayJson.Problem) : GraphInput :=
  ⟨P.h,P.c,P.es,P.mark0,P.m⟩

theorem expandChecked_wire_accepted (P : ReplayJson.Problem) (limit : ℕ)
    (seq : List (graphOf P.es).Vertex) (H : expandChecked P limit=.ok seq) :
    checkWire (fromCoverInput P) limit (wireSeq (graphOf P.es) seq)=true := by
  have R := (expandChecked_exact P limit).mp ⟨seq,H⟩
  apply (checkWire_exact (fromCoverInput P) limit _).mpr
  refine ⟨?_,seq,?_,?_⟩
  · exact R.1
  · exact readSeq_wireSeq _ _
  · exact ((graphOf P.es).checkHistory_iff P.m seq).mp (expandChecked_valid P limit seq H).1

#print axioms expandChecked_wire_accepted
#print axioms readSeq_wireSeq
#print axioms expandModel_wire_accepted
end BurningVerified.HistoryIO
