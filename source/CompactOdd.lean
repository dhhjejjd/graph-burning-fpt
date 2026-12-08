import BatchRuns
import OddChecked

namespace BurningOrdinary.Batch

def singletons (xs : List ℕ) : List Run :=
  xs.map fun r => ⟨r,r+1⟩

theorem expand_singletons (xs : List ℕ) : expandRuns (singletons xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Run.mk x (x+1)).expand ++ expandRuns (singletons xs) = x::xs
    rw [ih]
    simp [Run.expand,descending]

def owned (ps : List Lot) (i : ℕ) : List Run :=
  (ps.filter fun p => p.owner==i).map Lot.run

theorem expandRuns_append (a b : List Run) :
    expandRuns (a++b)=expandRuns a++expandRuns b := by
  simp [expandRuns,List.flatMap_append]

theorem charged_append (a b : List (ℕ×ℕ)) (i : ℕ) :
    charged (a++b) i = charged a i ++ charged b i := by
  simp [charged,List.filter_append,List.map_append]

theorem charged_lot (l : Lot) (i : ℕ) :
    charged l.expand i = if l.owner=i then l.run.expand else [] := by
  unfold charged Lot.expand
  rw [List.filter_map]
  by_cases E : l.owner=i <;> simp [E,Function.comp_def,List.map_map]

theorem expand_owned (ps : List Lot) (i : ℕ) :
    expandRuns (owned ps i)=charged (expandLots ps) i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change expandRuns (owned (p::ps) i) = charged (p.expand ++ expandLots ps) i
    rw [charged_append,charged_lot,← ih]
    by_cases E : p.owner=i
    · have Q : owned (p::ps) i = p.run::owned ps i := by simp [owned,E]
      rw [Q,if_pos E]
      rfl
    · have Q : owned (p::ps) i = owned ps i := by simp [owned,E]
      rw [Q,if_neg E,List.nil_append]

def runMass (rs : List Run) : ℕ := (rs.map squareMass).sum

theorem runMass_expand (rs : List Run) : mass odd (expandRuns rs)=runMass rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [expandRuns,List.flatMap_cons,mass_append,expand_mass,runMass,List.map_cons,List.sum_cons]
    exact congrArg (squareMass r+·) ih

end BurningOrdinary.Batch

namespace BurningPartition
open BurningOrdinary BurningOrdinary.Batch BurningReserve BurningRefill

def expandGroups {p : ℕ} (B : Fin (p+1) → List Run) : Fin (p+1) → List ℕ :=
  fun i => expandRuns (B i)

/-- The large phase is never expanded. Only the parameter-sized small
    phase and the refill gadget pieces are singletons in the output. -/
def exactCompact (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List Run) := do
  let gs ← buildGadgets H n K p
  let rs := gs.flatMap items
  let R := rs.toFinset
  let bs := List.ofFn (fun i => D i - nominal p K gs i)
  let (lots,ds) ← fitRuns (eligibleRuns H R K (m-K)) bs
  let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
  let refill : Fin (p+1) → List ℕ := Fin.lastCases
    (List.ofFn (fun i : Fin p => (refillAt p n K out gs i).2)).flatten
    (fun i => (refillAt p n K out gs i).1)
  pure (fun i => owned lots i ++ singletons (selectedAt out i ++ refill i))

theorem exactCompact_expand (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ) :
    (exactCompact H p n K m D).map expandGroups = exactRun H p n K m D := by
  unfold exactCompact exactRun
  cases G : buildGadgets H n K p with
  | none => rfl
  | some gs =>
    simp only [Bind.bind,Option.bind]
    let rs := gs.flatMap items
    let R := rs.toFinset
    let bs := List.ofFn (fun i => D i - nominal p K gs i)
    have X := fitRuns_exact (eligibleRuns H R K (m-K)) bs
    rw [eligibleRuns_exact] at X
    change ((do
      let (lots,ds) ← fitRuns (eligibleRuns H R K (m-K)) bs
      let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
      let refill : Fin (p+1) → List ℕ := Fin.lastCases
        (List.ofFn (fun i : Fin p => (refillAt p n K out gs i).2)).flatten
        (fun i => (refillAt p n K out gs i).1)
      pure (fun i => owned lots i ++ singletons (selectedAt out i ++ refill i))) :
        Option (Fin (p+1) → List Run)).map expandGroups = _
    cases F : fitRuns (eligibleRuns H R K (m-K)) bs with
    | none =>
      rw [F] at X
      change none = largeGroups odd (stream H R K (m-K)) bs at X
      change none = (largeGroups odd (stream H R K (m-K)) bs).bind _
      rw [← X]
      rfl
    | some out =>
      obtain ⟨lots,ds⟩ := out
      rw [F] at X
      change some (expandLots lots,ds)=largeGroups odd (stream H R K (m-K)) bs at X
      change some (expandGroups _) = (largeGroups odd (stream H R K (m-K)) bs).bind _
      rw [← X]
      simp only [Option.bind]
      apply congrArg some
      funext i
      simp [expandGroups,expandRuns_append,expand_singletons,expand_owned,assemble,List.append_assoc,R,rs]

def oddCompact (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List Run) :=
  let V := m^2 - ∑ x ∈ H, odd x
  let E : Fin (p+1) → ℕ := Fin.lastCases (D (Fin.last p) + (V-∑ i, D i))
    (fun i => D i.castSucc)
  exactCompact H p n (2*2^n) m E

theorem oddCompact_expand (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    (oddCompact H m p n D).map expandGroups=oddRun H m p n D := by
  simp only [oddCompact,oddRun,exactCompact_expand]

/-- Unlike materializing Finset.range m, this only visits supplied holes. -/
def compactScope (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) : Prop :=
  (holesList H).all (fun h => decide (h<m))=true ∧ admissible p H.card n ∧
    (∀ i, (2^n)^2≤D i) ∧ ∑ i,D i ≤ m^2-∑ x∈H, odd x

instance (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    Decidable (compactScope H m p n D) := by
  unfold compactScope
  infer_instance

theorem compactScope_iff (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    compactScope H m p n D ↔ Scope H m p n D := by
  simp [compactScope,Scope,Finset.subset_iff,List.all_eq_true]

open BurningVerified.CapacityList

def checkedCompact (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List Run) :=
  let n := findExponent p H.card
  if compactScope H m p n D then oddCompact H m p n D else none

theorem checkedCompact_expand (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ) :
    (checkedCompact H m p D).map expandGroups=checkedOdd H m p D := by
  by_cases S : Scope H m p (findExponent p H.card) D
  · simp [checkedCompact,checkedOdd,compactScope_iff,S,oddCompact_expand]
  · simp [checkedCompact,checkedOdd,compactScope_iff,S]

theorem checkedCompact_iff (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ) :
    (∃ B, checkedCompact H m p D=some B) ↔ Scope H m p (findExponent p H.card) D := by
  have X := checkedCompact_expand H m p D
  rw [← checkedOdd_iff H m p D, ← X]
  cases checkedCompact H m p D <;> simp

theorem checkedCompact_valid (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : checkedCompact H m p D=some B) :
    ResultOK H m p D (expandGroups B) := by
  apply checkedOdd_valid
  rw [← checkedCompact_expand H m p D,E]
  rfl

theorem checkedCompact_mass (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : checkedCompact H m p D=some B) :
    (∀ i : Fin p, runMass (B i.castSucc)=D i.castSucc) ∧
      runMass (B (Fin.last p)) =
        D (Fin.last p)+(m^2-∑ x∈H, odd x)-∑ i,D i := by
  obtain ⟨_,F,L⟩ := checkedCompact_valid H m p D B E
  simpa [expandGroups,runMass_expand] using And.intro F L

#print axioms exactCompact_expand
#print axioms checkedCompact_expand
#print axioms checkedCompact_valid
#print axioms checkedCompact_mass
end BurningPartition
