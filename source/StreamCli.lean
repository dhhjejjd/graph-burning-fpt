import StreamWire
open Lean BurningVerified
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def main : List String → IO UInt32
  | ["optimize", raw] => do
    match Named.streamOptimizeShort (← IO.FS.readFile raw) with
    | .error e => do IO.eprintln e; pure 2
    | .ok J => do IO.println J.compress; pure 0
  | ["pack", result] => do
    match Json.parse (← IO.FS.readFile result) >>= Named.readEitherOpt with
    | .error e => do IO.eprintln e; pure 2
    | .ok W => do IO.println W.shortJson.compress; pure 0
  | ["expand", result] => do
    match Json.parse (← IO.FS.readFile result) >>= Named.readEitherOpt with
    | .error e => do IO.eprintln e; pure 2
    | .ok W => do IO.println W.json.compress; pure 0
  | ["verify", raw, result] => do
    let ok := Named.checkEitherText (← IO.FS.readFile raw) (← IO.FS.readFile result)
    IO.println (if ok then "ACCEPTED" else "REJECTED")
    pure (if ok then 0 else 1)
  | _ => do
    IO.eprintln "optimize raw; pack|expand result; verify raw result"
    pure 2
