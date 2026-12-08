import HistoryCheck

namespace BurningVerified.HistoryEngine.Smoke

def pathEdge {n : ℕ} (a b : Fin n) : Bool :=
  (a.val+1 == b.val) || (b.val+1 == a.val)

def historySmoke : Bool :=
  let p := List.finRange 3
  let f := run p pathEdge 2 (fun _ => 1)
  let fs := schedule f
  let q := List.finRange 4
  let s := List.finRange 1
  let huge := schedule (run s pathEdge (10^30) (fun _ => 0))
  (fs == [1,0]) && check p pathEdge 2 fs &&
  check q pathEdge 3 [0,1,3] &&
  !check q pathEdge 3 [0,0,3] &&
  !check q pathEdge 2 [0,1,3] &&
  !check p pathEdge 1 [0] &&
  (huge == [0]) && check s pathEdge (10^30) huge

end BurningVerified.HistoryEngine.Smoke

def main : IO UInt32 := do
  if BurningVerified.HistoryEngine.Smoke.historySmoke then
    IO.println "History engine: prior-ash timing, fallback, budget, duplicate, incomplete, early huge-budget stop passed."
    pure 0
  else
    IO.eprintln "History engine smoke checks failed."
    pure 1
