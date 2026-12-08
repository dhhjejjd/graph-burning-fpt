import CompactOddCheck
import Lean.Data.Json

namespace BurningPartition.CompactVerifyCli
open Lean BurningOrdinary.Batch CompactCheck

def parseRun (j : Json) : Except String Run := do
  let xs ← j.getArr?
  match xs.toList with
  | [a,b] => pure ⟨← a.getNat?,← b.getNat?⟩
  | _ => throw "interval must have two endpoints"

def parseRow (j : Json) : Except String (List Run) := do
  let xs ← j.getArr?
  xs.toList.mapM parseRun

structure Decoded where
  p : Nat
  holes : Finset Nat
  m : Nat
  demand : Fin (p+1) → Nat
  groups : Fin (p+1) → List Run

def decode (j out : Json) : Except String Decoded := do
  let m ← (← j.getObjVal? "m").getNat?
  let holes ← (← (← j.getObjVal? "holes").getArr?).toList.mapM Json.getNat?
  let demands ← (← (← j.getObjVal? "demands").getArr?).toList.mapM Json.getNat?
  let rows ← (← (← out.getObjVal? "groups").getArr?).toList.mapM parseRow
  let masses ← (← (← out.getObjVal? "masses").getArr?).toList.mapM Json.getNat?
  let H := holes.toFinset
  if H.card ≠ holes.length then throw "repeated forbidden radius"
  if rows.map runMass ≠ masses then throw "reported masses do not match intervals"
  match demands with
  | [] => throw "at least one demand is required"
  | a::as =>
    let p := as.length
    if R : rows.length=p+1 then
      let D : Fin (p+1) → Nat := fun i => (a::as).get ⟨i.val, by simpa [p] using i.isLt⟩
      let B : Fin (p+1) → List Run := fun i => rows.get ⟨i.val, by rw [R]; exact i.isLt⟩
      pure ⟨p,H,m,D,B⟩
    else throw "wrong number of groups"

def Decoded.records (v : Decoded) : Nat :=
  ((List.ofFn v.groups).map List.length).sum

def verify (j out : Json) : Except String Nat := do
  let v ← decode j out
  if packCheck v.holes v.m v.demand v.groups then pure v.records
  else throw "coverage, mass or budget check failed"

theorem verify_sound (j out : Json) (n : Nat) (H : verify j out=.ok n) :
    ∃ v, decode j out=.ok v ∧ n=v.records ∧
      (∑ i,v.demand i)≤v.m^2-∑ h∈v.holes, BurningOrdinary.odd h ∧
      ResultOK v.holes v.m v.p v.demand (expandGroups v.groups) := by
  unfold verify at H
  cases E : decode j out with
  | error e =>
    rw [E] at H
    change Except.error e=Except.ok n at H
    contradiction
  | ok v =>
    rw [E] at H
    change (if packCheck v.holes v.m v.demand v.groups=true then Except.ok v.records
      else Except.error "coverage, mass or budget check failed")=Except.ok n at H
    by_cases P : packCheck v.holes v.m v.demand v.groups=true
    · rw [if_pos P] at H
      exact ⟨v,rfl,(Except.ok.inj H).symm,packCheck_sound _ _ _ _ P⟩
    · rw [if_neg P] at H
      contradiction

#print axioms verify_sound

end BurningPartition.CompactVerifyCli

def main (args : List String) : IO UInt32 := do
  match args with
  | [ip,op] =>
    let a ← IO.FS.readFile ip
    let b ← IO.FS.readFile op
    let result := do
      let inp ← Lean.Json.parse a
      let cert ← Lean.Json.parse b
      BurningPartition.CompactVerifyCli.verify inp cert
    match result with
    | .ok count => IO.println s!"Lean verified {count} ownership intervals"; pure 0
    | .error e => IO.eprintln e; pure 1
  | _ => IO.eprintln "usage: CompactOddVerifyCli input.json certificate.json"; pure 2
