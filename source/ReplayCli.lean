import ReplayJson

def main : List String → IO UInt32
  | [path] => do
    let contents ← IO.FS.readFile path
    match Lean.Json.parse contents >>= BurningVerified.ReplayJson.parseProblem with
    | .error e =>
      IO.eprintln ("REJECTED: " ++ e)
      pure 1
    | .ok P =>
      if P.accept then
        IO.println ("ACCEPTED: m=" ++ toString P.m ++ ", markers=" ++ toString P.h ++
          ", corridors=" ++ toString P.c ++ ", blocks=" ++ toString P.blocks.length)
        pure 0
      else
        IO.eprintln "REJECTED: order, mark coverage, or corridor tiling"
        pure 1
  | _ => do
    IO.eprintln "usage: lean --run ReplayJson.lean certificate.json"
    pure 2
