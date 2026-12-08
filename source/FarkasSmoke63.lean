import SmallFarkas
import ChartCramer
open Lean BurningVerified Symbolic Symbolic.Refute Symbolic.Refute.Transport
set_option maxHeartbeats 0

namespace FarkasSmoke63

def big : ℤ := 10^80+7

def box (rhs : ℤ) : Numbered := ⟨2,[
  denseRow (![big,0]:Fin 2→ℤ) rhs,
  denseRow (![-1,0]:Fin 2→ℤ) (-1),
  denseRow (![0,1]:Fin 2→ℤ) 1,
  denseRow (![0,-1]:Fin 2→ℤ) 0]⟩

def smoke : IO Unit := do
  let A := box (big-1)
  let some use := reconstructSupport A (![0,1]:Fin 2→ℕ) | throw (IO.userError "missing proof")
  if !checkNumbered A (.close use) then throw (IO.userError "independent replay rejected")
  let mutations := [(reconstructSupport A (![0,0]:Fin 2→ℕ)).isSome,
    (reconstructSupport A (![0,11]:Fin 2→ℕ)).isSome,
    (reconstructSupport A (![0,1,2,3]:Fin 4→ℕ)).isSome,
    (reconstructSupport (box big) (![0,1]:Fin 2→ℕ)).isSome]
  if mutations.any id then throw (IO.userError "accepted invalid support or feasible instance")
  IO.println ((Json.mkObj [("columns",toJson A.width),("rows",toJson A.rows.length),
    ("uses",toJson use),("maxMultiplierBits",toJson ((use.map fun u=>u.2.log2+1).foldl max 0))]).compress)
  IO.println "four deliberately invalid requests rejected"
end FarkasSmoke63

def main : IO Unit := FarkasSmoke63.smoke
