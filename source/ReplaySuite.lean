import ReplayJson

def main : List String → IO UInt32
  | [manifest] => do
    let rows ← IO.FS.lines manifest
    let mut checked := 0
    for row in rows do
      if row.isEmpty then continue
      match row.splitOn "\t" with
      | [expected,path] =>
        IO.println ("checking "++path)
        let result := BurningVerified.ReplayJson.acceptsText (← IO.FS.readFile path)
        if result != (expected=="1") then
          IO.eprintln ("unexpected verdict: "++path++" => "++toString result)
          return 1
        checked := checked+1
      | _ =>
        IO.eprintln "bad manifest"
        return 2
    IO.println (toString checked ++ " original/boundary/mutation JSON cases passed.")
    pure 0
  | _ => pure 2
