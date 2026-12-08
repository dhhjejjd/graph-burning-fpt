import ThreeDecide

namespace BurningVerified.Named
open HistoryEngine

def finiteTuples {V : Type} (xs : List V) : ℕ → List (List V)
  | 0 => [[]]
  | k+1 => xs.flatMap fun v => (finiteTuples xs k).map (v::·)

theorem finiteTuples_complete {V : Type} (xs : List V) (full : ∀ v, v∈xs) (w : List V) :
    w∈finiteTuples xs w.length := by
  induction w with
  | nil => simp [finiteTuples]
  | cons v w I =>
    exact List.mem_flatMap.mpr ⟨v,full v,List.mem_map_of_mem I⟩

def RawInput.tinyCandidates (A : RawInput) (k : ℕ) : List (List String) :=
  ((List.range (k+1)).flatMap (finiteTuples (List.finRange A.names.size))).map
    (fun ss => ss.map (fun i => A.names[i]))

def RawInput.solveTiny (A : RawInput) (k : ℕ) : Option (List String) :=
  (A.tinyCandidates k).find? (withBudget A k).checkNames

theorem RawInput.solveTiny_checked (A : RawInput) (k : ℕ) (ns : List String)
    (S : A.solveTiny k=some ns) : (withBudget A k).checkNames ns=true :=
  List.find?_some (p := (withBudget A k).checkNames) S

theorem RawInput.solveTiny_empty_iff (A : RawInput) (k : ℕ) :
    A.solveTiny k=none ↔ ¬burns A k := by
  constructor
  · intro N B
    obtain ⟨t,T,h,L,C⟩ := B
    let ss := h.reverse.map Prod.snd
    have Len : ss.length=t := by simp [ss,legal_length L]
    have St : stamp 0 [] ss=h := schedule_stamp L
    let ns := ss.map fun c => A.names[c]
    have M : ns∈A.tinyCandidates k := List.mem_map_of_mem
      (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr (by omega),by
        rw [← Len]
        exact finiteTuples_complete _ (by simp) ss⟩)
    have H : (withBudget A k).checkNames ns=true := by
      refine ((withBudget A k).checkNames_exact ns).mpr ⟨ss,A.readNames_roundtrip _,?_,?_,?_⟩
      · change ss.length≤k
        simpa [Len] using T
      · change Legal A.edge ss.length (stamp 0 [] ss)
        rwa [Len,St]
      · change ∀ v,Burned A.edge ss.length (stamp 0 [] ss) v
        rwa [Len,St]
    have V := List.find?_eq_none.mp N _ M
    simp [H] at V
  · intro B
    cases E : A.solveTiny k with
    | none => rfl
    | some ns =>
      obtain ⟨ss,_,T,L,C⟩ := ((withBudget A k).checkNames_exact ns).mp (A.solveTiny_checked k ns E)
      exact (B ⟨ss.length,T,_,L,C⟩).elim

theorem direct_names_checked (A : RawInput) :
    (withBudget A A.names.size).checkNames ((directIndices A).map (fun i => A.names[i]))=true := by
  obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
  exact ((withBudget A A.names.size).checkNames_exact _).mpr
    ⟨directIndices A,A.readNames_roundtrip _,T,L,C⟩

#print axioms RawInput.solveTiny_empty_iff
#print axioms direct_names_checked
end BurningVerified.Named
