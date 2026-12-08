import ThinLayout
import ColumnModel

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList
variable {h c q m : ℕ} (G : Corridors (Fin h) (Fin c))

/-- Definitionally executable, unlike the noncomputable cardinal presentation. -/
def dim : ℕ := (longIds G).length

def edgeAt (j : Fin (dim G)) : Fin c := (longIds G).get j

theorem edgeAt_long (j : Fin (dim G)) : 1<G.len (edgeAt G j) :=
  (mem_longIds G _).mp (List.get_mem _ _)

theorem edgeAt_injective : Function.Injective (edgeAt G) :=
  ((List.nodup_finRange c).filter _).injective_get

theorem edgeAt_surjective_long (e : G.Long) : ∃ j, edgeAt G j=e.val :=
  List.mem_iff_get.mp ((mem_longIds G _).mpr e.property)

noncomputable def edgeEquiv : Fin (dim G) ≃ G.Long :=
  Equiv.ofBijective (fun j => ⟨edgeAt G j,edgeAt_long G j⟩)
    ⟨fun _ _ E => edgeAt_injective G (congrArg Subtype.val E),
      fun e => by obtain ⟨j,E⟩ := edgeAt_surjective_long G e; exact ⟨j, Subtype.ext E⟩⟩

theorem ofFn_edge_perm (f : Fin c → ℕ) :
    (List.ofFn fun j : Fin (dim G) => f (edgeAt G j)).Perm
      (List.ofFn fun j : Fin G.longCount => f (G.longEquiv.symm j).val) := by
  let Q : Fin (dim G) ≃ Fin G.longCount := (edgeEquiv G).trans G.longEquiv
  let g (j : Fin G.longCount) := f (G.longEquiv.symm j).val
  have N : dim G=G.longCount := longIds_length G
  let W : Equiv.Perm (Fin (dim G)) := Q.trans (finCongr N.symm)
  have E (j : Fin (dim G)) : g (finCongr N (W j))=f (edgeAt G j) := by
    simp [g,W,Q]
    rfl
  have K := W.ofFn_comp_perm (g ∘ finCongr N)
  have Z : (g ∘ finCongr N) ∘ W=(fun j => f (edgeAt G j)) := funext E
  rw [Z] at K
  have Cast {a b : ℕ} (P : a=b) (l : Fin b→ℕ) :
      List.ofFn (l ∘ finCongr P)=List.ofFn l := by
    subst b
    rfl
  rwa [Cast N g] at K

theorem affine_perm {S : RSet m} {a b : List ℕ} (P : a.Perm b) :
    Corridors.affineFeasible S a ↔ Corridors.affineFeasible S b := by
  rw [← Corridors.affineFeasible_iff,← Corridors.affineFeasible_iff]
  exact ⟨fun H => H.permute P,fun H => H.permute P.symm⟩

def gap (tag : Fin q → Tag h c) (x r : Fin q → ℕ) (j : Fin (dim G)) : ℕ :=
  gapVal G tag x r (edgeAt G j)

theorem gap_order_iff (tag : Fin q→Tag h c) (x r : Fin q→ℕ) (S : RSet m) :
    Corridors.affineFeasible S (List.ofFn (gap G tag x r)) ↔
    Corridors.affineFeasible S (List.ofFn fun j : Fin G.longCount =>
      (gapExpr G (layout tag) (G.longEquiv.symm j).val).eval (layoutVal x r)) :=
  affine_perm (ofFn_edge_perm G (gapVal G tag x r))

end BurningVerified.Symbolic.Thin
