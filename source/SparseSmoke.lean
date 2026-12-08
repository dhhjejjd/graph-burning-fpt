import SparseSystems

namespace BurningVerified.Symbolic.Smoke
open Corridors

def singleton : Corridors (Fin 1) (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun e => Fin.elim0 e⟩

def triangle : Corridors (Fin 1) (Fin 1) :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 3,fun _ => by decide⟩

def passes {q c} (v : Var q c → ℤ) (rs : List (SparseRow (Var q c))) : Bool :=
  rs.all (fun a => decide (dot v a.terms ≤ a.rhs))

theorem passes_iff {q c} (v : Var q c → ℤ) (rs : List (SparseRow (Var q c))) :
    passes v rs = true ↔ ∀ a∈rs,a.holds v := by
  simp [passes,List.all_eq_true,SparseRow.holds]

def singletonZeroModel (m : ℕ) : Bool :=
  (emitSparse singleton m).any (fun s => passes (fun _ => 0) s.2)

def triModel : Var 1 1 → ℤ
  | .ball (_,true) => 1
  | .slot _ _ false => -1
  | _ => 0

def triangleModel : Bool :=
  let f := affineF triangle 2 (fun _ : Fin 1 => Sum.inl 0) [0] 1
  f.systems.any (fun g => passes triModel (compileSystem g))

def smoke : Bool :=
  !singletonZeroModel 0 && singletonZeroModel 1 &&
    singletonZeroModel (10^30) && triangleModel

def main : IO Unit := do
  if smoke then IO.println "Sparse emitter: four executable checks passed."
  else throw (IO.userError "Sparse emitter checks failed.")

#print axioms passes_iff
end BurningVerified.Symbolic.Smoke

def main := BurningVerified.Symbolic.Smoke.main
