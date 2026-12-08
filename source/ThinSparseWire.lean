import ThinRunClosure

namespace BurningVerified.Symbolic.Thin
open Corridors HistoryIO ReplayJson Lean

def physicalIds (P : GraphInput) : List ℕ := (longIds P.net).map Fin.val

def fillRows (P : GraphInput) (r : Fin (dim P.net)→Json) (e : Fin P.c) : Json :=
  if H : (longIds P.net).idxOf e<dim P.net then r ⟨(longIds P.net).idxOf e,H⟩
  else Json.arr #[]

theorem fillRows_at (P : GraphInput) (r : Fin (dim P.net)→Json) (j : Fin (dim P.net)) :
    fillRows P r (edgeAt P.net j)=r j := by
  have N : (longIds P.net).Nodup := (List.nodup_finRange P.c).filter _
  have E : (longIds P.net).idxOf (edgeAt P.net j)=j.val := by
    change (longIds P.net).idxOf ((longIds P.net)[j.val]'j.isLt)=j.val
    exact N.idxOf_getElem j.val j.isLt
  simp [fillRows,E,j.isLt,Fin.eta]

theorem fillRows_write {P : GraphInput} (Q : RunModelPlan P)
    (S : ∀ e,P.net.len e≤1 → Q.rows e=[]) :
    fillRows P (fun j => writeRunRow (Q.rows (edgeAt P.net j))) =
      fun e => writeRunRow (Q.rows e) := by
  funext e
  by_cases E : 1<P.net.len e
  · obtain ⟨j,J⟩ := edgeAt_surjective_long P.net ⟨e,E⟩
    change edgeAt P.net j=e at J
    rw [← J,fillRows_at]
  · have A : ¬(longIds P.net).idxOf e<dim P.net :=
      fun I => E ((mem_longIds P.net e).mp (List.idxOf_lt_length_iff.mp I))
    simp [fillRows,A,S e (by omega : P.net.len e≤1),writeRunRow]

def writeSparseDoc {P : GraphInput} (Q : RunModelPlan P) : Json :=
  Json.mkObj [("version",toJson (1:ℕ)),("m",toJson P.m),("vertices",toJson P.net.numberVertices),
    ("specials",Json.arr ((Q.sources.map (writeRunSource (P:=P))).toArray)),
    ("edge_ids",Json.arr (((physicalIds P).map toJson).toArray)),
    ("effective_rows",Json.arr (Array.ofFn (fun j : Fin (dim P.net) =>
      writeRunRow (Q.rows (edgeAt P.net j)))))]

/-- Reconstruct only the c corridor rows (not the vertices or the radii).
    Refuse an incorrect version, id list or effective row count. -/
def inflateSparseDoc (P : GraphInput) (j : Json) : Except String Json := do
  let v ← natKey j "version"
  if v≠1 then throw "unsupported sparse interval format"
  let m ← j.getObjVal? "m"
  let n ← j.getObjVal? "vertices"
  let ss ← j.getObjVal? "specials"
  let ids ← (← arrKey j "edge_ids").toList.mapM Json.getNat?
  if ids≠physicalIds P then throw "effective edge ids do not match the input"
  let rows ← arrKey j "effective_rows"
  if H : rows.size=dim P.net then
    let r : Fin (dim P.net)→Json := fun i => rows[i.val]'(by rw [H]; exact i.isLt)
    pure (Json.mkObj [("m",m),("vertices",n),("specials",ss),
      ("rows",Json.arr (Array.ofFn (fillRows P r)))])
  else throw "wrong number of effective corridor rows"

theorem inflateSparseDoc_complete {P : GraphInput} (Q : RunModelPlan P)
    (S : ∀ e,P.net.len e≤1 → Q.rows e=[]) :
    inflateSparseDoc P (writeSparseDoc Q)=.ok (writeRunDoc Q) := by
  let J := writeSparseDoc Q
  let rs := Array.ofFn (fun j : Fin (dim P.net) => writeRunRow (Q.rows (edgeAt P.net j)))
  have V : natKey J "version"=.ok 1 := rfl
  have M : J.getObjVal? "m"=.ok (toJson P.m) := rfl
  have N : J.getObjVal? "vertices"=.ok (toJson P.net.numberVertices) := rfl
  have B : J.getObjVal? "specials"=.ok (Json.arr ((Q.sources.map (writeRunSource (P:=P))).toArray)) := rfl
  have I : arrKey J "edge_ids"=.ok (((physicalIds P).map toJson).toArray) := rfl
  have A : arrKey J "effective_rows"=.ok rs := rfl
  have X : rs.size=dim P.net := Array.size_ofFn
  change inflateSparseDoc P J=.ok (writeRunDoc Q)
  unfold inflateSparseDoc
  simp only [V,M,N,B,I,A,X,Bind.bind,Except.bind,Pure.pure,Except.pure,
    ne_self_iff_false,if_false,dif_pos, json_nums_roundtrip]
  have Eq : (fun i : Fin (dim P.net) => rs[i.val]'(by rw [X]; exact i.isLt)) =
      (fun j => writeRunRow (Q.rows (edgeAt P.net j))) := by
    funext i
    simp [rs]
  rw [Eq,fillRows_write Q S]
  have C : Array.ofFn (fun e => writeRunRow (Q.rows e))=((List.ofFn Q.rows).map writeRunRow).toArray := by
    apply Array.toList_inj.mp
    simp [List.map_ofFn,Function.comp_def]
  rw [C]
  rfl

def verifySparseDoc (P : GraphInput) (j : Json) : Except String (RunModelPlan P) :=
  inflateSparseDoc P j >>= verifyThinRunDoc P

theorem verifySparseDoc_sound (P : GraphInput) (j : Json) (W : RunModelPlan P)
    (_E : verifySparseDoc P j=.ok W) : HistoryEngine.coversBudget P.net.Edge P.m W.plan :=
  W.covers

theorem prepared_sparse_verified (P : GraphInput) (M : ModelCert) (Q : RunModelPlan P)
    (E : prepareRunModel P M=.ok Q) :
    verifySparseDoc P (writeSparseDoc Q)=.ok Q := by
  unfold verifySparseDoc
  rw [inflateSparseDoc_complete Q (prepared_short_empty P M Q E)]
  exact prepared_verified P M Q E

theorem sparse_doc_iff (P : GraphInput) :
    (∃ doc Q,verifySparseDoc P doc=.ok Q) ↔
      ∃ t≤P.m, ∃ ss, Legal P.net.Edge t ss ∧ ∀ v, Burned P.net.Edge t ss v := by
  constructor
  · rintro ⟨j,Q,A⟩
    exact legal_of_cover Q.plan (verifySparseDoc_sound P j Q A)
  · intro H
    obtain ⟨M,Q,E⟩ := (recoverPlan_iff_burnable P).mpr H
    exact ⟨writeSparseDoc Q,Q,prepared_sparse_verified P M Q E⟩

#print axioms inflateSparseDoc_complete
#print axioms prepared_sparse_verified
#print axioms sparse_doc_iff
end BurningVerified.Symbolic.Thin
