import RefuteOptimize

namespace BurningVerified.Symbolic.Refute
open Lean

def jsonUses (xs : List Use) : Json :=
  .arr ((xs.map fun (i,k) => Json.arr #[toJson i,toJson k]).toArray)

def jsonTerms (xs : List (Term ℕ)) : Json :=
  .arr ((xs.map fun (i,k) => Json.arr #[toJson i,toJson k]).toArray)

def jsonPins (xs : List Pin) : Json :=
  .arr ((xs.map fun p => Json.arr #[toJson p.value,toJson p.lower,toJson p.upper]).toArray)

def proofJson : Proof → Json
  | .close rows => .arr #[toJson (0:ℕ),jsonUses rows]
  | .cut rows k p => .arr #[toJson (1:ℕ),toJson k,jsonUses rows,proofJson p]
  | .split ts b p q => .arr #[toJson (2:ℕ),jsonTerms ts,toJson b,proofJson p,proofJson q]
  | .point bad pins => .arr #[toJson (3:ℕ),toJson bad,jsonPins pins]

def proofDepth : Proof → ℕ
  | .close _ | .point _ _ => 1
  | .cut _ _ p => 1+proofDepth p
  | .split _ _ p q => 1+max (proofDepth p) (proofDepth q)

def bundleFields (ps : List Proof) : List (String × Json) :=
  [("proofs",Json.arr (ps.map proofJson).toArray),
    ("depth",toJson ((ps.map proofDepth).foldl max 0))]

def answerJson (a : Answer) : Json :=
  match a with
  | .model xs => Json.mkObj [("kind",toJson "model"),("values",toJson xs)]
  | .refutation p => Json.mkObj [("kind",toJson "refutation"),("proof",proofJson p),("depth",toJson (proofDepth p))]

def feasibleJson (M : HistoryIO.ModelCert) : Json :=
  Json.mkObj [("kind",toJson "model"),("branch",toJson M.branch),("values",toJson M.values)]

end BurningVerified.Symbolic.Refute
