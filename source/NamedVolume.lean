import WeightedVolume
import NamedBudget

namespace BurningVerified.Named
open HistoryEngine

inductive VolumeTarget where
  | all
  | labels (contents : List String)
  deriving DecidableEq, Repr

def RawInput.volumeTarget (A : RawInput) :
    VolumeTarget → Except String (Finset (Fin A.names.size))
  | .all => .ok Finset.univ
  | .labels names => do
    let xs ← A.readNames names
    let T := xs.toFinset
    if T.card=xs.length then pure T else throw "duplicate target vertex"

def RawInput.ballProfile (A : RawInput) (T : Finset (Fin A.names.size)) (k : ℕ) : List ℕ :=
  Volume.profile (arcBool A.arcs) T k

/-- At or above the vertex count the explicit graph has a trivial schedule.
    The guard prevents allocating a binary-sized budget even for untrusted input. -/
def RawInput.volumeBlocks (A : RawInput) (k : ℕ) (T : Finset (Fin A.names.size)) : Bool :=
  if k<A.names.size then decide ((A.ballProfile T k).sum<T.card) else false

theorem RawInput.ballProfile_exact (A : RawInput) (T : Finset (Fin A.names.size)) (k : ℕ) :
    A.ballProfile T k=(List.range k).map (Volume.capacity (arcBool A.arcs) T) :=
  Volume.profile_exact _ _ _

theorem RawInput.volumeBlocks_sound (A : RawInput) (k : ℕ) (T : Finset (Fin A.names.size))
    (E : A.volumeBlocks k T=true) : ¬burns A k := by
  unfold RawInput.volumeBlocks at E
  split at E
  · have S : (A.ballProfile T k).sum<T.card := of_decide_eq_true E
    exact Volume.target_obstruction (arcBool A.arcs) (fun _ _ => Iff.rfl) T k S
  · contradiction

def RawInput.isolates (A : RawInput) : Finset (Fin A.names.size) :=
  Finset.univ.filter fun v => ¬∃ u, arcBool A.arcs v u=true

theorem RawInput.isolate_mem (A : RawInput) (v : Fin A.names.size) :
    v∈A.isolates ↔ ∀ u, ¬A.edge v u := by
  simp [RawInput.isolates,RawInput.edge,rawEdge,not_exists]

/-- Small non-exhaustive heuristic. Every chosen target is subsequently
    rechecked. Failure to find a target has no semantic meaning. -/
def RawInput.chooseVolume (A : RawInput) (k : ℕ) : Option VolumeTarget :=
  if A.volumeBlocks k Finset.univ then some .all
  else
    let ids := (List.finRange A.names.size).filter fun v => decide (v∈A.isolates)
    if A.volumeBlocks k ids.toFinset then some (.labels (ids.map fun i => A.names[i]))
    else none

theorem RawInput.volumeTarget_roundtrip (A : RawInput) (xs : List (Fin A.names.size))
    (N : xs.Nodup) :
    A.volumeTarget (.labels (xs.map fun i => A.names[i]))=.ok xs.toFinset := by
  have H := List.toFinset_card_of_nodup N
  change (do
    let ys ← A.readNames (xs.map (fun i => A.names[i]))
    if ys.toFinset.card=ys.length then pure ys.toFinset else throw "duplicate target vertex")=.ok xs.toFinset
  rw [A.readNames_roundtrip xs]
  simp [H,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem RawInput.chooseVolume_sound (A : RawInput) (k : ℕ) (T : VolumeTarget)
    (E : A.chooseVolume k=some T) :
    ∃ S, A.volumeTarget T=.ok S ∧ A.volumeBlocks k S=true := by
  unfold RawInput.chooseVolume at E
  split at E
  · rename_i H
    obtain rfl := Option.some.inj E
    exact ⟨Finset.univ,rfl,H⟩
  · let ids := (List.finRange A.names.size).filter fun v => decide (v∈A.isolates)
    change (if A.volumeBlocks k ids.toFinset then some (.labels (ids.map fun i => A.names[i]))
      else none)=some T at E
    split at E
    · rename_i H
      obtain rfl := Option.some.inj E
      have N : ids.Nodup := (List.nodup_finRange _).filter _
      exact ⟨ids.toFinset,A.volumeTarget_roundtrip ids N,H⟩
    · contradiction

/-- Unlisted vertices have weight zero. Reject duplicate target labels so
    that the intended multiplicity cannot be changed by an ambiguous file. -/
def RawInput.weightVector (A : RawInput) (entries : List (String×ℕ)) :
    Except String (Fin A.names.size → ℕ) := do
  let ids ← A.readNames (entries.map Prod.fst)
  if ids.toFinset.card=ids.length then
    let rows := ids.zip (entries.map Prod.snd)
    pure (fun v => ((rows.find? fun p => p.1==v).map Prod.snd).getD 0)
  else throw "duplicate weighted vertex"

def RawInput.weightedBlocks (A : RawInput) (k : ℕ) (w : Fin A.names.size → ℕ) : Bool :=
  if k<A.names.size then decide
    ((Volume.weightedProfile (arcBool A.arcs) w k).sum < Volume.weightMass w Finset.univ)
  else false

theorem RawInput.weightedBlocks_sound (A : RawInput) (k : ℕ) (w : Fin A.names.size → ℕ)
    (E : A.weightedBlocks k w=true) : ¬burns A k := by
  unfold RawInput.weightedBlocks at E
  split at E
  · exact Volume.weightedObstruction (arcBool A.arcs) (fun _ _ => Iff.rfl) w k (of_decide_eq_true E)
  · contradiction

#print axioms RawInput.weightedBlocks_sound
#print axioms RawInput.volumeBlocks_sound
#print axioms RawInput.chooseVolume_sound
end BurningVerified.Named
