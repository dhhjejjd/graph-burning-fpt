import PoolWire
set_option maxHeartbeats 2100000
namespace BurningVerified.Symbolic.FastMatrix
variable {h c : ℕ} {β : Type*}

def streamWith (G : Corridors (Fin h) (Fin c)) (m : ℕ) (visit : Tagged G → β ⊕ List Refute.Proof) : β ⊕ List Refute.Proof :=
  traverse (fun q =>
    let fees := feeChoices m q (Thin.dim G)
    traverse (fun tag =>
      let base := baseRows G m tag ++ markRows tag
      traverse (fun order =>
        let front := base ++ orderRows order
        streamMenus (fun a =>
          traverse (fun b => visit (⟨q,tag,front++a++b⟩ : Tagged G)) fees)
          (geometryMenus G tag (gapEdges G)) []) (List.finRange q).permutations)
      (thinLayouts G q))
    (List.range (min h m+1))

theorem streamWith_exact (G : Corridors (Fin h) (Fin c)) (m : ℕ) (visit : Tagged G → β ⊕ List Refute.Proof) :
    streamWith G m visit = traverse visit (tagged G m) := by
  simp [streamWith,tagged,traverse_flatMap,traverse_map,Function.comp_def,streamMenus_exact,geometry]

#print axioms streamWith_exact
end BurningVerified.Symbolic.FastMatrix
