import RecordRecovery
import Mathlib.Tactic.NormNum

namespace BurningVerified.Example
open Corridors

def budget : Nat := 10^30
def leftRadius := budget-1
def rightRadius := budget-2
def middle := runWidth 0 (budget-2)
def length := leftRadius+1+middle+rightRadius

def graph : Corridors Bool Unit :=
  { left := fun _ => false
    right := fun _ => true
    len := fun _ => length
    pos := fun _ => by norm_num [length,leftRadius,rightRadius,middle,runWidth,budget] }

def records : List graph.Record :=
  [.run () (leftRadius+1) 0 (budget-2),
   .fixed rightRadius (.inl true),
   .fixed leftRadius (.inl false)]

theorem checked_records : graph.RecordCover budget records := by
  constructor
  · simp [ByRadius,records,Record.lo,Record.hi,rightRadius,leftRadius]
    norm_num [budget]
  · intro v
    cases v
    · refine ⟨leftRadius,0,.inl false,?_,?_,ToMark.mark (MarkerRoute.done false),?_⟩
      · norm_num [leftRadius,budget]
      · simp [records]
      · omega
    · refine ⟨rightRadius,0,.inl true,?_,?_,ToMark.mark (MarkerRoute.done true),?_⟩
      · norm_num [rightRadius,budget]
      · simp [records]
      · omega
  · intro e
    cases e
    refine ⟨leftRadius,rightRadius,?_,?_,?_⟩
    · refine RawSide.routed (r:=leftRadius) (s:=.inl false) (d:=0) ?_ ?_
        (ToMark.mark (MarkerRoute.done false)) (by omega)
      · norm_num [leftRadius,budget]
      · simp [records]
    · refine RawSide.routed (r:=rightRadius) (s:=.inl true) (d:=0) ?_ ?_
        (ToMark.mark (MarkerRoute.done true)) (by omega)
      · norm_num [rightRadius,budget]
      · simp [records]
    · have E : graph.len ()-1-leftRadius-rightRadius = middle := by
        change length-1-leftRadius-rightRadius=middle
        unfold length
        omega
      rw [E,show middle=runWidth 0 (budget-2)+0 by rfl]
      refine RawTile.run (lo:=0) (n:=budget-2) ?_ ?_ ?_ (RawTile.empty _)
      · change leftRadius+1+middle≤length
        unfold length
        omega
      · omega
      · simp [records]

theorem checked_legal_burn :
    ∃ t≤budget, ∃ h, Legal graph.Edge t h ∧ ∀ v, Burned graph.Edge t h v :=
  graph.records_burn (.inl false) checked_records

theorem checked_simple : ∀ v, ¬ graph.Edge v v := by
  apply graph.edgeIrrefl
  intro e H
  change length=1 at H
  norm_num [length,leftRadius,rightRadius,middle,runWidth,budget] at H

theorem checked_vertex_count : Fintype.card graph.Vertex = length+1 := by
  rw [graph.card_vertex]
  change 2+(length-1)=length+1
  have L := graph.pos ()
  change 0<length at L
  omega

#print axioms checked_simple
#print axioms checked_vertex_count
#print axioms checked_records
#print axioms checked_legal_burn
end BurningVerified.Example
