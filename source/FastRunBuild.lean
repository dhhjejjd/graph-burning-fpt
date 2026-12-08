import FastRunPhases
import BandSchedule

namespace BurningVerified.FastRecovery
open BurningBand BurningOrdinary.Batch BurningVerified.CapacityList
open scoped BigOperators

def setRows {s} (F : Fin s→Finset ℕ) : List (List Run) :=
  List.ofFn (fun i => encodeSet (F i))

def stagedRuns (H : Finset ℕ) (m q D : ℕ) (small mid tail : List ℕ) :
    Option (List (List Run)) := do
  let (_,F) ← witness m q (min D (small.max?.getD 0)) H (profileOf small)
  let (T,B) ← middleRuns (prefixHoles H F) mid
  let C ← suffixRuns T m tail
  pure (setRows F++B++C)

theorem stagedRuns_build {m p q D Q : ℕ} {H : Finset ℕ} {small mid tail : List ℕ}
    (Hrange : ∀ r∈H,r<m) (C : H.card≤q)
    (top : ∀ d∈small,d≤D)
    (count : H.card+(small.map Nat.sqrt).sum+3*mid.length≤Q)
    (middle : ∀ d∈mid,16*(Q+1)≤d ∧ d<m)
    (tailSize : tail.length≤p+1)
    (last : ∀ d∈tail,(2^findExponent p Q)^2≤d)
    (fee : ℕ) (F : solve m q D H (profileOf small)=some fee)
    (B : fee+BurningBand.mass H+mid.sum+tail.sum≤m^2) :
    ∃ rows, stagedRuns H m q D small mid tail=some rows ∧
      Ledger H m (small++mid++tail) rows := by
  let d := profileOf small
  let E := min D (small.max?.getD 0)
  have Fee : solve m q E H d = some fee := (solve_min_actual H C D small).trans F
  have Top (i : Fin small.length) : d i≤D := top _ (List.getElem_mem i.isLt)
  obtain ⟨O,Y⟩ := witness_returns _ _ _ _ _ Fee
  obtain ⟨_,V,M⟩ := witness_correct Y
  have Hopt := (solve_exact C Top fee).mp F
  have N (U) (J : Valid m H d U) : cost O≤cost U := by rw [M]; exact Hopt.choose_spec.2.2 U J
  let H0 := prefixHoles H O
  have CA := prefixHoles_count H O
  have W : (∑ i, (O i).card) ≤ (small.map Nat.sqrt).sum := by
    rw [← sqrt_profileOf]
    exact Finset.sum_le_sum (fun i _ => optimum_small V N i)
  have Qn : H0.card+3*mid.length≤Q := by
    change H0.card ≤ _ at CA
    omega
  have R0 := prefixHoles_range V Hrange
  have A0 := ledger_of_sets d O V
  have Hmass : BurningBand.mass H0=BurningBand.mass H+fee := by
    rw [prefixHoles_mass V,M]
  obtain ⟨T,rows,U,J,L,S,R,Owned,G⟩ := middleRuns_build H0 mid R0 Qn middle
  have J' : T.card≤Q := J.trans Qn
  have Tcap : tail.sum≤m^2-BurningBand.mass T := by rw [L,Hmass]; omega
  obtain ⟨endRows,Z,LG⟩ := suffixRuns_build T tail R J' tailSize last Tcap
  have App : Ledger H m (small++mid) (setRows O++rows) := by
    simpa only [d,of_profileOf,setRows] using A0.append G (prefixHoles_subset H O) (prefixHoles_mem H O)
  have Xt : ∀ r∈realized (setRows O++rows), r∈T := by
    intro r R
    rw [realized_append] at R
    exact (List.mem_append.mp R).elim (fun U => S (prefixHoles_mem _ _ _ U)) (Owned r)
  have NT : H⊆T := (prefixHoles_subset H O).trans S
  refine ⟨setRows O++rows++endRows,?_,App.append LG NT Xt⟩
  simp only [stagedRuns,Y,U,Z,Bind.bind,Option.bind,Pure.pure,H0,E,d]

#print axioms stagedRuns_build
end BurningVerified.FastRecovery
