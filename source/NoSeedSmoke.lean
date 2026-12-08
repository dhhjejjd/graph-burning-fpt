import StreamWire
open Lean BurningVerified
open BurningVerified.Symbolic.FastMatrix

def main : List String → IO UInt32
  | [file] => do
    let .ok A := Named.readRawText (← IO.FS.readFile file) | pure 2
    let B := Named.withBudget A 3
    if H : 0<B.names.size then
      let C := B.compress H
      if (trySeed C.compact).isSome then
        IO.eprintln "unexpected seed"
        pure 2
      else
        match solveProjectedNative C.compact with
        | .ok (.inl _) => IO.println "NO SEED; VERIFIED STREAM MODEL"; pure 0
        | _ => IO.eprintln "no matrix model"; pure 2
    else pure 2
  | _ => pure 2
