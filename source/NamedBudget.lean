import NamedAutoText
import AutoCounts

namespace BurningVerified.Named
open Lean HistoryEngine
variable (A : RawInput)

def literalPlan (a : Fin A.names.size) (i : ℕ) : Fin A.names.size :=
  if H : i<A.names.size then ⟨i,H⟩ else a

theorem literalPlan_covers (a : Fin A.names.size) :
    coversBudget A.edge A.names.size (literalPlan A a) := by
  intro v
  refine ⟨v.val,v.isLt,?_⟩
  simpa [literalPlan,v.isLt] using Ball.self A.edge (A.names.size-v.val-1) v

def directIndices : List (Fin A.names.size) :=
  if H : 0<A.names.size then
    schedule (legalizeArcs (List.finRange A.names.size) A.arcs (literalPlan A ⟨0,H⟩)
      A.names.size start)
  else []

theorem directIndices_valid :
    checkRaw A.arcs A.names.size (directIndices A)=true := by
  unfold directIndices
  split
  · rename_i H
    unfold checkRaw
    rw [legalizeArcs_eq]
    exact run_schedule_checks _ (by simp) _ (fun a b => Iff.rfl) _
      (literalPlan A ⟨0,H⟩) (literalPlan_covers A ⟨0,H⟩)
  · rename_i Z
    have E : A.names.size=0 := by omega
    apply (checkRaw_iff A.arcs _ _).mpr
    exact ⟨by simp,Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩

def fastNames : Except String (List String) :=
  if A.names.size≤A.m then
    .ok ((directIndices A).map (fun i => A.names[i]))
  else .error "budget below the trivial vertex-count bound; use the exact model route"

theorem fastNames_exact : (∃ ns, fastNames A=.ok ns) ↔ A.names.size≤A.m := by
  by_cases H : A.names.size≤A.m <;> simp [fastNames,H]

theorem fastNames_checked (ns : List String) (R : fastNames A=.ok ns) : A.checkNames ns=true := by
  have B := (fastNames_exact A).mp ⟨ns,R⟩
  change (if A.names.size≤A.m then Except.ok ((directIndices A).map (fun i => A.names[i]))
    else Except.error _) = Except.ok ns at R
  rw [if_pos B] at R
  injection R with J
  subst ns
  unfold RawInput.checkNames
  rw [A.readNames_roundtrip]
  obtain ⟨T,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
  exact (checkRaw_iff A.arcs _ _).mpr ⟨T.trans B,L,C⟩

def burns (m : ℕ) : Prop := ∃ t≤m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v

theorem burns_clamp (m : ℕ) : burns A m ↔ burns A (min m A.names.size) := by
  constructor
  · rintro ⟨t,T,ss,L,C⟩
    have N := legal_length_le L (List.finRange A.names.size) (by simp)
    exact ⟨t,Nat.le_min.mpr ⟨T,by simpa using N⟩,ss,L,C⟩
  · rintro ⟨t,T,ss,L,C⟩
    exact ⟨t,T.trans (Nat.min_le_left _ _),ss,L,C⟩

/-- For an explicit graph, rebuild the same topology with a budget no
    larger than the input vertex count. This does not reinterpret a model
    generated with the original budget: generate it after clamping. -/
def clamp : RawInput := { A with m := min A.m A.names.size }

theorem clamp_model_iff (H : 0<A.names.size) :
    (∃ M, ((clamp A).compress H).compact.accept M=true) ↔ burns A A.m := by
  exact ((clamp A).compress_complete H).trans (burns_clamp A A.m).symm

#print axioms fastNames_checked
#print axioms burns_clamp
#print axioms clamp_model_iff
end BurningVerified.Named
