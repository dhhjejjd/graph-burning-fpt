import ReplayCore

namespace BurningVerified.Corridors
universe u v
variable {M : Type u} {C : Type v} (G : Corridors M C)

structure TileResult (m : Nat) (L : List G.Record) (e : C) (start n : Nat) : Type _ where
  proof : G.RawTile m L e start n

def checkTiles [DecidableEq C] (m : Nat) (e : C)
    (ss : List (Source G)) (blocks : List (Chunk C))
    (selected : List {r // r∈blocks}) (start n : Nat) :
    Option (TileResult G m (G.records ss blocks) e start n) :=
  match selected with
  | [] => if eq : n=0 then some ⟨eq.symm ▸ RawTile.empty start⟩ else none
  | ⟨row,mem⟩ :: rem => by
    rcases row with ⟨c,a,b,s,short⟩
    exact if ce : c=e then (by
      subst c
      exact if se : s=start then (by
        subst s
        exact if R : a≤b ∧ b<m then
          match short with
          | some len =>
            if P : a=b ∧ 0<len ∧ len≤2*a+1 ∧ start+len≤G.len e ∧ len≤n then do
              let tail ← checkTiles m e ss blocks rem (start+len) (n-len)
              have tile : G.RawTile m (G.records ss blocks) e start (len+(n-len)) :=
                RawTile.short P.2.2.2.1 P.2.2.1 (by omega)
                  (G.mem_chunk mem) tail.proof
              pure ⟨(show len+(n-len)=n by omega) ▸ tile⟩
            else none
          | none =>
            let count := b+1-a
            let w := runWidth a count
            if P : start+w≤G.len e ∧ w≤n then do
              let tail ← checkTiles m e ss blocks rem (start+w) (n-w)
              have tile : G.RawTile m (G.records ss blocks) e start (w+(n-w)) :=
                RawTile.run P.1 (by omega) (G.mem_chunk mem) tail.proof
              pure ⟨(show w+(n-w)=n by omega) ▸ tile⟩
            else none
        else none) else none) else none
termination_by structural selected

structure PathResult (m : Nat) (L : List G.Record) (e : C) where
  A : G.Span m L e false
  B : G.Span m L e true
  sectionProof : G.RawTile m L e (A.w+1) (G.len e-1-A.w-B.w)

def checkPath [DecidableEq C] (T : G.Table) (m : Nat) (ss : List (Source G))
    (blocks : List (Chunk C)) (e : C) : Option (PathResult G m (G.records ss blocks) e) := do
  let A := G.span T m ss blocks e false
  let B := G.span T m ss blocks e true
  let tile ← G.checkTiles m e ss blocks (blocks.attach.filter (fun r => r.val.e==e))
    (A.w+1) (G.len e-1-A.w-B.w)
  pure ⟨A,B,tile.proof⟩

structure Checked (m : Nat) (ss : List (Source G)) (blocks : List (Chunk C)) : Type _ where
  proof : G.RecordCover m (G.records ss blocks)

end BurningVerified.Corridors

namespace BurningVerified.ReplayInput
open Corridors

def verify {h c : Nat} (G : Corridors (Fin h) (Fin c)) (m : Nat)
    (ss : List (Source G)) (blocks : List (Chunk (Fin c))) :
    Option (Checked G m ss blocks) := do
  let tableData := G.cachedData (List.finRange c)
  let T := G.lookupCache tableData
  let marks ← allFin (fun a => G.markCert T m ss blocks a)
  let paths ← allFin (fun e => G.checkPath T m ss blocks e)
  letI : Decidable (G.ByRadius (G.records ss blocks)) :=
    show Decidable ((G.records ss blocks).Pairwise (fun a b : G.Record => a.hi≤b.lo))
      from inferInstance
  if H : G.ByRadius (G.records ss blocks) then
    pure ⟨⟨H,fun a => (marks a).sound,fun e =>
      ⟨(paths e).A.w,(paths e).B.w,(paths e).A.sound,(paths e).B.sound,
        (paths e).sectionProof⟩⟩⟩
  else none

theorem verified {h c : Nat} (G : Corridors (Fin h) (Fin c)) (m : Nat)
    (ss : List (Source G)) (blocks : List (Chunk (Fin c))) (default : G.Vertex)
    (H : (verify G m ss blocks).isSome = true) :
    ∃ t≤m, ∃ s, Legal G.Edge t s ∧ ∀ v, Burned G.Edge t s v := by
  cases E : verify G m ss blocks with
  | none => simp [E] at H
  | some cert => exact G.records_burn default cert.proof

#print axioms verified
end BurningVerified.ReplayInput
