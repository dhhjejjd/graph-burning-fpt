import OddExec
import CapacityPolicy

namespace BurningPartition
open BurningOrdinary
open BurningVerified.CapacityList
open scoped BigOperators

def Scope (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) : Prop :=
  H ⊆ Finset.range m ∧ admissible p H.card n ∧
    (∀ i, (2^n)^2 ≤ D i) ∧ ∑ i, D i ≤ m^2 - ∑ a∈H, odd a

instance (H : Finset ℕ) (m p n : ℕ) (D : Fin (p+1) → ℕ) :
    Decidable (Scope H m p n D) := by
  unfold Scope
  infer_instance

def checkedOdd (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List ℕ) :=
  let n := findExponent p H.card
  if Scope H m p n D then oddRun H m p n D else none

def ResultOK (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List ℕ) : Prop :=
  (List.ofFn B).flatten.Perm (stream H ∅ 0 m) ∧
  (∀ i : Fin p, mass odd (B i.castSucc)=D i.castSucc) ∧
  mass odd (B (Fin.last p)) =
    D (Fin.last p) + (m^2 - ∑ a∈H, odd a)-∑ i,D i

theorem checkedOdd_iff (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ) :
    (∃ B, checkedOdd H m p D=some B) ↔ Scope H m p (findExponent p H.card) D := by
  by_cases S : Scope H m p (findExponent p H.card) D
  · obtain ⟨_,Run,_,_,_⟩ := oddRun_ok H m p _ D S.1 S.2.1 S.2.2.1 S.2.2.2
    exact ⟨fun _ => S,fun _ => ⟨_,by simpa [checkedOdd,S] using Run⟩⟩
  · simp [checkedOdd,S]

theorem checkedOdd_valid {H : Finset ℕ} {m p : ℕ} {D : Fin (p+1) → ℕ}
    {B : Fin (p+1) → List ℕ} (A : checkedOdd H m p D=some B) :
    ResultOK H m p D B := by
  by_cases S : Scope H m p (findExponent p H.card) D
  · simp only [checkedOdd,if_pos S] at A
    obtain ⟨W,E,P,F,L⟩ := oddRun_ok H m p _ D S.1 S.2.1 S.2.2.1 S.2.2.2
    rw [A] at E
    obtain rfl := Option.some.inj E
    exact ⟨P,F,L⟩
  · simp [checkedOdd,S] at A

#print axioms checkedOdd_iff
#print axioms checkedOdd_valid
end BurningPartition
