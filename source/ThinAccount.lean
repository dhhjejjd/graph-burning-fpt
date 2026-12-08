import ThinNamed

namespace BurningVerified.Symbolic.Thin
open Corridors HistoryIO
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

theorem choices_length :
    (choices G).length=((List.range (h+1)).map fun q =>
      (h+dim G)^q*(Nat.factorial (dim G)*(dim G+1))).sum := by
  unfold choices
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [flat_length_const _ _ (Nat.factorial (dim G)*(dim G+1))]
  · rw [thinLayouts_length,show G.longCount=dim G from (longIds_length G).symm]
  · intro tag _
    rw [flat_length_const _ _ (dim G+1),List.length_permutations,List.length_finRange]
    intro order _
    simp

theorem matrices_length (m : ℕ) : (emit G m).length=(choices G).length := by simp [emit]

/-- Selecting a known branch does not construct any other matrix. -/
def select (m j : ℕ) : Option Numbered :=
  ((choices G)[j]?).map (caseNumbered G m)

theorem select_exact (m j : ℕ) : select G m j=(emit G m)[j]? := by
  simp [select,emit,List.getElem?_map]

structure Plan (P : GraphInput) where
  C : Choice P.h P.c (dim P.net)
  D : Payload C
  check : PayloadOK P.net (m:=P.m) D
  pos : C∈choices P.net
  groups : List (List (Fin P.m))
  run : fullGroups P.net D check=some groups

def prepare (P : GraphInput) (M : ModelCert) (limit : ℕ) : Except String (Plan P) :=
  if limit<P.m then .error "radius expansion limit exceeded"
  else match E : decode P.net P.m M.branch M.values with
    | none => .error "integer model rejected"
    | some D =>
      let V := decode_valid P.net E
      match F : fullGroups P.net D.2 V.2 with
      | none => .error "ordinary placement failed"
      | some gs => .ok ⟨D.1,D.2,V.2,List.mem_of_getElem? V.1,gs,F⟩

theorem Plan.keeps_slots {P : GraphInput} (R : Plan P) :
    R.groups.take R.C.cut=decodedGroups P.m R.D :=
  fullGroups_prefix P.net R.D R.check R.run

theorem Plan.covers {P : GraphInput} (R : Plan P) :
    P.net.ListAssignment (decodedSources P.net R.D R.check)
      (owner P.net (Compact.groupOwner R.groups R.C.order)) := by
  obtain ⟨gs,F,OK⟩ := fullGroups_ok P.net R.D R.check R.pos
  have E := Option.some.inj (F.symm.trans R.run)
  exact assembled P.net R.D R.check R.pos R.groups (E ▸ OK)

theorem prepare_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ R,prepare P M limit=.ok R) ↔ P.m≤limit ∧ ∃ D,
      decode P.net P.m M.branch M.values=some D := by
  by_cases H : limit<P.m
  · simp [prepare,H,show ¬P.m≤limit by omega]
  · simp only [prepare,if_neg H,show P.m≤limit by omega,true_and]
    split
    · rename_i E; simp [E]
    · rename_i D E
      obtain ⟨T,V⟩ := decode_valid P.net E
      obtain ⟨gs,W,_⟩ := fullGroups_ok P.net D.2 V (List.mem_of_getElem? T)
      have Z : fullGroups P.net D.2 (decode_valid P.net E).2=some gs := W
      simp [E]
      split
      · rename_i bad
        rw [Z] at bad
        contradiction
      · exact ⟨_,rfl⟩

#print axioms choices_length
#print axioms select_exact
#print axioms Plan.covers
#print axioms prepare_exact
end BurningVerified.Symbolic.Thin
