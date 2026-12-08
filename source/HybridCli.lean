import HybridBisect
import CappedWide
import MemoryWide
import BucketRaw
import BoundedCosts

open Lean BurningVerified Named HistoryEngine

def result (r : Except String Json) : IO UInt32 := do
  match r with
  | .ok j => IO.println j.compress; pure 0
  | .error e => IO.eprintln e; pure 1

def toNatE (s : String) : Except String ℕ :=
  ReplayJson.fromOpt "expected a nonnegative budget" s.toNat?

def parseRawFile (p : String) : IO (Except String RawInput) := do
  pure (readRawText (← IO.FS.readFile p))

def parseJsonFile (p : String) : IO (Except String Json) := do
  pure (Json.parse (← IO.FS.readFile p))

def volumeInfo (A : RawInput) (k : ℕ) (U : VolumeTarget) : Except String Json := do
  let T ← A.volumeTarget U
  if A.names.size≤k then
    pure (Json.mkObj [("blocked",toJson false),("reason",toJson "budget already at least the vertex count")])
  else
    let p := A.ballProfile T k
    pure (Json.mkObj [("required",toJson T.card),("caps",toJson p),
      ("available",toJson p.sum),("blocked",toJson (decide (p.sum<T.card)))])

def weightInfo (A : RawInput) (k : ℕ) (xs : List (String×ℕ)) : Except String Json := do
  let w ← A.weightVector xs
  if A.names.size≤k then
    pure (Json.mkObj [("blocked",toJson false),("reason",toJson "budget already at least the vertex count")])
  else
    let p := Volume.weightedProfile (arcBool A.arcs) w k
    let t := Volume.weightMass w Finset.univ
    pure (Json.mkObj [("required",toJson t),("caps",toJson p),
      ("available",toJson p.sum),("blocked",toJson (decide (p.sum<t)))])

def checkedWrite (A : RawInput) (D : HybridData) : Except String Json := do
  let _ ← checkHybridOptimal A D
  pure (writeHybrid D)

theorem optimize33Json_certified (A : RawInput) :
    ∃ J, ∃ (W : Sigma (CompactOptimalChecked A)),
      optimizeHybridJson A=.ok J ∧ verify33 A J=.ok W ∧ W.1=A.burningNumber := by
  obtain ⟨D,W,E,V,K,N,_,_⟩ := optimizeHybrid_certified A
  refine ⟨writeHybrid D.certificate,⟨D.certificate.rounds,W⟩,?_,?_,K⟩
  · simp [optimizeHybridJson,E,Except.map]
  · rw [verify33_hybrid]
    exact verifyHybrid_write A D.certificate W N V

def pruningReport (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    let u := A.boundedMeasured k
    let p := A.prunedMeter k none
    let q := A.prunedMeter k weights
    let m := A.memoMeter k weights
    .ok (Json.mkObj [("feasible",toJson u.1),("plain",toJson u.2),
      ("cardinality",toJson p.2),("withWeights",toJson q.2),
      ("memoized",toJson m.2.1),("cachedFailures",toJson m.2.2)])
  else .error "prune-report supports only budgets zero through four"

def limitedReport (A : RawInput) (k fuel : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    let R := A.limitedNames k fuel weights
    let fields := [("nodes",toJson (fuel-R.remaining)),("remaining",toJson R.remaining)]
    match R.answer with
    | none => .ok (Json.mkObj (("status",toJson "unknown")::fields))
    | some none => .ok (Json.mkObj (("status",toJson "infeasible")::fields))
    | some (some xs) => .ok (Json.mkObj (("status",toJson "feasible")::("names",namesJson xs)::fields))
  else .error "bounded-limit supports only budgets zero through four"

def compactReport (A : RawInput) (k : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    let R := A.compactStats k weights
    .ok (Json.mkObj [("feasible",toJson R.feasible),("nodes",toJson R.nodes),
      ("cachedFailures",toJson R.cachedFailures),("queries",toJson R.queries),
      ("depthTests",toJson R.depthTests),("setTests",toJson R.setTests),
      ("oldTailBallPositions",toJson R.oldTailBallPositions)])
  else .error "compact-report supports only budgets zero through four"

def cacheCapReport (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    let R := A.cappedMemoMeter k cap weights
    .ok (Json.mkObj [("feasible",toJson R.1),("nodes",toJson R.2.1),
      ("cachedFailures",toJson R.2.2),("capacity",toJson cap)])
  else .error "cache-cap-report supports only budgets zero through four"

def cacheCapSolve (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    match A.solveCompactCapped k cap weights with
    | some xs => .ok (Json.mkObj [("feasible",toJson true),("names",namesJson xs)])
    | none => .ok (Json.mkObj [("feasible",toJson false)])
  else .error "cache-cap-solve supports only budgets zero through four"

def bucketReport (A : RawInput) (k cap : ℕ) (flat : Bool)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    let R := A.bucketStats k cap weights flat
    .ok (Json.mkObj [("feasible",toJson R.feasible),("nodes",toJson R.nodes),
      ("cachedFailures",toJson R.cachedFailures),("queries",toJson R.queries),
      ("setTests",toJson R.setTests),("candidateTests",toJson R.candidateTests),
      ("capacity",toJson cap)])
  else .error "bucket diagnostics support only budgets zero through four"

def bucketSolve (A : RawInput) (k cap : ℕ)
    (weights : Option (Fin A.names.size → ℕ)) : Except String Json :=
  if k≤4 then
    match A.solveBucket k cap weights with
    | some xs => .ok (Json.mkObj [("feasible",toJson true),("names",namesJson xs)])
    | none => .ok (Json.mkObj [("feasible",toJson false)])
  else .error "bucket-solve supports only budgets zero through four"

def main : List String → IO UInt32
  | ["capped-wide-solve",raw,fuel] => do
    let ar ← parseRawFile raw
    result (do optimizeCappedJson (← ar) (← toNatE fuel))
  | ["capped-wide-stats",raw,fuel] => do
    let ar ← parseRawFile raw
    result (do
      let C ← optimizeCapped (← ar) (← toNatE fuel)
      pure (Json.mkObj [("certificate",writeAdaptive C.result.certificate),
        ("route",toJson C.route.label),("cappedSeedNodes",toJson C.seedNodes),
        ("coreProbes",toJson C.result.probes),("hardCalls",toJson C.result.hardCalls)]))
  | ["memory-wide-solve",raw,cap] => do
    let ar ← parseRawFile raw
    result (do optimizeMemoryWideJson (← ar) (← toNatE cap))
  | ["memory-wide-stats",raw,cap] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let c ← toNatE cap
      let W ← optimizeMemoryWide A c
      pure (Json.mkObj [("certificate",writeAdaptive W.certificate),("capacity",toJson c),
        ("probes",toJson W.probes),("hardCalls",toJson W.hardCalls)]))
  | ["bucket-wide-solve",raw,cap] => do
    let ar ← parseRawFile raw
    result (do optimizeBucketWideJson (← ar) (← toNatE cap))
  | ["bucket-report",raw,b,cap] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      bucketReport A k c false none)
  | ["bucket-report",raw,b,cap,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        bucketReport A k c false (some w)
      else throw "bucket diagnostics support only budgets zero through four")
  | ["bucket-reference",raw,b,cap] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      bucketReport A k c true none)
  | ["bucket-reference",raw,b,cap,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        bucketReport A k c true (some w)
      else throw "bucket diagnostics support only budgets zero through four")
  | ["bucket-solve",raw,b,cap] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      bucketSolve A k c none)
  | ["bucket-solve",raw,b,cap,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        bucketSolve A k c (some w)
      else throw "bucket diagnostics support only budgets zero through four")
  | ["wide-solve",raw] => do
    let ar ← parseRawFile raw
    result (do optimizeWideJson (← ar))
  | ["wide-stats",raw] => do
    let ar ← parseRawFile raw
    result (do
      let W ← optimizeWide (← ar)
      pure (Json.mkObj [("certificate",writeAdaptive W.certificate),
        ("probes",toJson W.probes),("hardCalls",toJson W.hardCalls)]))
  | ["bounded-limit",raw,b,fuel] => do
    let ar ← parseRawFile raw
    result (do limitedReport (← ar) (← toNatE b) (← toNatE fuel) none)
  | ["bounded-limit",raw,b,fuel,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        limitedReport A k (← toNatE fuel) (some w)
      else throw "bounded-limit supports only budgets zero through four")
  | ["compact-report",raw,b] => do
    let ar ← parseRawFile raw
    result (do compactReport (← ar) (← toNatE b) none)
  | ["compact-report",raw,b,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        compactReport A k (some w)
      else throw "compact-report supports only budgets zero through four")
  | ["cache-cap-report",raw,b,cap] => do
    let ar ← parseRawFile raw
    result (do cacheCapReport (← ar) (← toNatE b) (← toNatE cap) none)
  | ["cache-cap-solve",raw,b,cap] => do
    let ar ← parseRawFile raw
    result (do cacheCapSolve (← ar) (← toNatE b) (← toNatE cap) none)
  | ["cache-cap-report",raw,b,cap,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        cacheCapReport A k c (some w)
      else throw "cache-cap-report supports only budgets zero through four")
  | ["cache-cap-solve",raw,b,cap,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      let c ← toNatE cap
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        cacheCapSolve A k c (some w)
      else throw "cache-cap-solve supports only budgets zero through four")
  | ["prune-report",raw,b] => do
    let ar ← parseRawFile raw
    result (do pruningReport (← ar) (← toNatE b) none)
  | ["prune-report",raw,b,weightFile] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weightFile
    result (do
      let A ← ar
      let k ← toNatE b
      if k≤4 then
        let w ← A.weightVector (← readWeights (← wr))
        pruningReport A k (some w)
      else throw "prune-report supports only budgets zero through four")
  | ["bounded-nodes",raw,b] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      if k≤4 then
        let P := A.boundedMeasured k
        pure (Json.mkObj [("feasible",toJson P.1),("nodes",toJson P.2)])
      else throw "bounded-nodes supports only budgets zero through four")
  | ["bounded-solve",raw,b] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      if k≤4 then
        match A.solvePruned k with
        | some ns => pure (Json.mkObj [("feasible",toJson true),("names",namesJson ns)])
        | none => pure (Json.mkObj [("feasible",toJson false)])
      else throw "bounded-solve supports only budgets zero through four")
  | ["solve-exact-four",raw] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      match A.solveExactFour with
      | some D => pure (Json.mkObj [("optimumFour",toJson true),("certificate",writePairNames D)])
      | none => pure (Json.mkObj [("optimumFour",toJson false)]))
  | ["adaptive-solve",raw] => do
    let ar ← parseRawFile raw
    result (do optimizeAdaptiveJson (← ar))
  | ["adaptive-stats",raw] => do
    let ar ← parseRawFile raw
    result (do
      let W ← optimizeAdaptive (← ar)
      pure (Json.mkObj [("certificate",writeAdaptive W.certificate),
        ("probes",toJson W.probes),("hardCalls",toJson W.hardCalls)]))
  | ["solve",raw] => do
    let ar ← parseRawFile raw
    result (do optimizeHybridJson (← ar))
  | ["solve-stats",raw] => do
    let ar ← parseRawFile raw
    result (do
      let W ← optimizeHybrid (← ar)
      pure (Json.mkObj [("certificate",writeHybrid W.certificate),
        ("probes",toJson W.probes),("hardCalls",toJson W.hardCalls)]))
  | ["solve-three",raw] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      match A.solveThree with
      | some ns => pure (Json.mkObj [("feasible",toJson true),("names",namesJson ns)])
      | none => pure (Json.mkObj [("feasible",toJson false)]))
  | ["solve-exact-three",raw] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      match A.solveExactThree with
      | some D => pure (Json.mkObj [("optimumThree",toJson true),("certificate",writePairNames D)])
      | none => pure (Json.mkObj [("optimumThree",toJson false)]))
  | ["probe-info",raw,b] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      if H : 0<A.names.size then
        if k≤A.names.size then
          let P := hybridProbe A H k
          let typ := match P.1 with
            | .inl _ => "accepted-model"
            | .inr (.volume _) => "target-volume"
            | .inr (.boxed _) => "boxed"
            | .inr (.weighted _) => "weighted"
          pure (Json.mkObj [("hardCalls",toJson P.2),("result",toJson typ)])
        else throw "probe budget exceeds original vertex count"
      else throw "empty graph already has optimum zero")
  | ["pair-profile",raw,b] => do
    let ar ← parseRawFile raw
    result (do
      let A ← ar
      let k ← toNatE b
      pure (Json.mkObj [("blocked",toJson (A.pairBlocks k Finset.univ))]))
  | ["pair-verify",raw,cert] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cert
    result (do
      let W ← verifyPairNames (← ar) (← cr)
      pure (Json.mkObj [("accepted",toJson true),("rounds",toJson W.1)]))
  | ["verify",raw,cert] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cert
    result (do
      let W ← verify34 (← ar) (← cr)
      pure (Json.mkObj [("accepted",toJson true),("rounds",toJson W.1)]))
  | ["names",raw,cert] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cert
    result (do
      let W ← verify34 (← ar) (← cr)
      pure (namesJson (W.2.names ())))
  | ["profile",raw,b] => do
    let ar ← parseRawFile raw
    result (do volumeInfo (← ar) (← toNatE b) .all)
  | ["profile",raw,b,target] => do
    let ar ← parseRawFile raw
    let tr ← parseJsonFile target
    result (do volumeInfo (← ar) (← toNatE b) (← readTarget (← tr)))
  | ["weights",raw,b,weights] => do
    let ar ← parseRawFile raw
    let wr ← parseJsonFile weights
    result (do weightInfo (← ar) (← toNatE b) (← readWeights (← wr)))
  | ["auto",raw,b,cover] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cover
    result (do
      let A ← ar
      let k ← toNatE b
      let C ← cr
      let U ← ReplayJson.fromOpt "no automatic volume witness; supply a target or use a boxed proof"
        (A.chooseVolume (k-1))
      checkedWrite A ⟨k,some C,.volume U⟩)
  | ["from-model",raw,b,model,target] => do
    let ar ← parseRawFile raw
    let mr ← parseJsonFile model
    let tr ← parseJsonFile target
    result (do
      let A ← ar
      let k ← toNatE b
      let M ← Symbolic.Compact.IO.parseCertificate (← mr)
      let U ← readTarget (← tr)
      if H : 0<A.names.size then
        let D ← candidateVolume A H k M U
        checkedWrite A D
      else throw "empty graph has no positive model")
  | [mode,raw,b,cover,lower] => do
    let ar ← parseRawFile raw
    let cr ← parseJsonFile cover
    let lr ← parseJsonFile lower
    result (do
      let A ← ar
      let k ← toNatE b
      let C ← cr
      let J ← lr
      if mode="volume" then
        let L ← readTarget J
        checkedWrite A ⟨k,some C,.volume L⟩
      else if mode="weighted" then
        let L ← readWeights J
        checkedWrite A ⟨k,some C,.weighted L⟩
      else throw "use volume or weighted")
  | _ => do
    IO.eprintln "usage: adaptive-solve RAW | adaptive-stats RAW | capped-wide-solve RAW FUEL | capped-wide-stats RAW FUEL | wide-solve RAW | wide-stats RAW | memory-wide-solve RAW CAP | memory-wide-stats RAW CAP | bucket-wide-solve RAW CAP | bucket-report RAW B CAP [WEIGHTS] | bucket-reference RAW B CAP [WEIGHTS] | bucket-solve RAW B CAP [WEIGHTS] | bounded-solve RAW B | bounded-nodes RAW B | bounded-limit RAW B FUEL [WEIGHTS] | prune-report RAW B [WEIGHTS] | compact-report RAW B [WEIGHTS] | cache-cap-report RAW B CAP [WEIGHTS] | cache-cap-solve RAW B CAP [WEIGHTS] | solve-exact-four RAW | verify RAW CERT | names RAW CERT | legacy: solve, solve-stats, solve-three, solve-exact-three, pair-profile, pair-verify, profile, weights, auto, from-model, volume, weighted"
    pure 2
