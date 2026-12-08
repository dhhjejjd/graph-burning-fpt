import ReplayJson
import PointDistance

open BurningVerified Corridors

def main : List String → IO UInt32
  | [path] => do
    match Lean.Json.parse (← IO.FS.readFile path) >>= ReplayJson.parseProblem with
    | .error e => IO.eprintln e; pure 1
    | .ok P =>
      let G := ReplayJson.graphOf P.es
      let N := 1000
      let rows := P.ss.map fun z =>
        P.ss.map fun x => G.anyCap z.home N x.home.loc
      for row in rows do
        IO.println (String.intercalate " " (row.map toString))
      pure 0
  | _ => pure 2
