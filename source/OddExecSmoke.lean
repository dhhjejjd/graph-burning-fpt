import OddExec
import CapacityPolicy

namespace BurningPartition.Smoke
open BurningOrdinary
open BurningVerified.CapacityList

def runCase (p m : ℕ) (H : Finset ℕ) (slack : ℕ) : Bool :=
  let n := findExponent p H.card
  let limit := (2^n)^2
  let D : Fin (p+1) → ℕ := fun i => limit + i.val*17 + slack
  let want := (List.ofFn D).sum
  let available := stream H ∅ 0 m
  let V := mass odd available
  if want>V then false
  else match oddRun H m p n D with
    | none => false
    | some B =>
      let out := List.ofFn B
      (out.flatten.mergeSort (·≤·) == available.reverse) &&
        (List.finRange p).all (fun i => mass odd (B i.castSucc) == D i.castSucc) &&
        (mass odd (B (Fin.last p)) == D (Fin.last p) + V - want)

def main : IO UInt32 := do
  if runCase 1 3200 {0,2,99,2051} 13 &&
      runCase 2 7300 {1,4,5,231,4097,6000} 28 &&
      runCase 0 45 {2,7,28} 3
  then
    IO.println "Executable odd partition: exact item conservation, prescribed early groups and residual last group passed in three cases."
    pure 0
  else
    IO.eprintln "Odd partition smoke checks failed."
    pure 1
end BurningPartition.Smoke

def main := BurningPartition.Smoke.main
