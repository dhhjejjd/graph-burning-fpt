import RefuteCore
import StandardBurning

namespace BurningVerified.Symbolic.Refute
open Corridors Compact HistoryIO

/-- Rebuild only the next matrix as its proof is consumed. Case order is the
    emitted order; neither ids nor matrices are supplied by the prover. -/
def scan {α : Type*} (build : α → Numbered) : List α → List Proof → Bool
  | [],[] => true
  | c::cs,p::ps => checkNumbered (build c) p && scan build cs ps
  | _,_ => false

theorem scan_length {α : Type*} (f : α → Numbered) (cs : List α) (ps : List Proof)
    (H : scan f cs ps=true) : ps.length=cs.length := by
  induction cs generalizing ps with
  | nil => cases ps <;> simp_all [scan]
  | cons c cs ih =>
    cases ps with
    | nil => simp [scan] at H
    | cons p ps =>
      simp only [scan,Bool.and_eq_true] at H
      simp [ih ps H.2]

theorem scan_sound {α : Type*} (f : α → Numbered) (cs : List α) (ps : List Proof)
    (H : scan f cs ps=true) (c : α) (C : c∈cs) : ¬∃ xs, Symbolic.check (f c) xs=true := by
  induction cs generalizing ps with
  | nil => contradiction
  | cons a as ih =>
    cases ps with
    | nil => simp [scan] at H
    | cons p ps =>
      simp only [scan,Bool.and_eq_true] at H
      rcases List.mem_cons.mp C with rfl|C
      · exact checkNumbered_sound _ _ H.1
      · exact ih ps H.2 C

def checkAll (P : GraphInput) (ps : List Proof) : Bool :=
  scan (caseNumbered P.net P.m) (choices P.h P.c) ps

theorem checkAll_length (P : GraphInput) (ps : List Proof) (H : checkAll P ps=true) :
    ps.length=P.systems.length := by
  unfold Compact.IO.Input.systems
  rw [numbered_has_choices,List.length_map]
  exact scan_length _ _ _ H

theorem checkAll_sound (P : GraphInput) (ps : List Proof) (H : checkAll P ps=true) :
    ¬∃ M, P.accept M=true := by
  rintro ⟨M,U⟩
  unfold Compact.IO.Input.accept at U
  split at U
  · contradiction
  · rename_i Q E
    have S : Q∈P.systems := List.mem_of_getElem? E
    unfold Compact.IO.Input.systems at S
    rw [numbered_has_choices] at S
    obtain ⟨c,C,rfl⟩ := List.mem_map.mp S
    exact scan_sound _ _ _ H c C ⟨M.values,U⟩

end BurningVerified.Symbolic.Refute

namespace BurningVerified.Named
open HistoryEngine Corridors HistoryIO Symbolic.Refute

def withBudget (A : RawInput) (k : ℕ) : RawInput := { A with m := k }

def checkNoBurn (A : RawInput) (k : ℕ) (ps : List Proof) : Bool :=
  if H : 0<A.names.size then checkAll ((withBudget A k).compress H).compact ps
  else false

theorem checkNoBurn_sound (A : RawInput) (k : ℕ) (ps : List Proof)
    (B : checkNoBurn A k ps=true) : ¬burns A k := by
  unfold checkNoBurn at B
  split at B
  · rename_i H
    exact fun W => checkAll_sound _ ps B (((withBudget A k).compress_complete H).mpr W)
  · contradiction

theorem checkNoBurn_hasCases (A : RawInput) (k : ℕ) (ps : List Proof)
    (B : checkNoBurn A k ps=true) :
    ∃ H : 0<A.names.size, ps.length=((withBudget A k).compress H).compact.systems.length := by
  unfold checkNoBurn at B
  split at B
  · rename_i H
    exact ⟨H,checkAll_length _ _ B⟩
  · contradiction

def checkOptimal (A : RawInput) (ns : List String) (ps : List Proof) : Bool :=
  match A.readNames ns with
  | .error _ => false
  | .ok ss =>
    checkRaw A.arcs A.m ss &&
      match ss.length with
      | 0 => ps.isEmpty
      | k+1 => checkNoBurn A k ps

theorem checkOptimal_sound (A : RawInput) (ns : List String) (ps : List Proof)
    (H : checkOptimal A ns ps=true) :
    ∃ ss, A.readNames ns=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (stamp 0 [] ss) ∧
      (∀ v, Burned A.edge ss.length (stamp 0 [] ss) v) ∧
      ∀ k<ss.length, ¬burns A k := by
  unfold checkOptimal at H
  split at H
  · contradiction
  · rename_i ss R
    simp only [Bool.and_eq_true] at H
    obtain ⟨T,L,U⟩ := (checkRaw_iff A.arcs A.m ss).mp H.1
    refine ⟨ss,R,T,L,U,?_⟩
    intro k K W
    cases E : ss.length with
    | zero => omega
    | succ t =>
      have D : checkNoBurn A t ps=true := by simpa only [E] using H.2
      obtain ⟨s,S,hs,J,C⟩ := W
      have N : s≤t := by omega
      exact checkNoBurn_sound A t ps D ⟨s,N,hs,J,C⟩

/-- Used by a producer to know the exact matrices for the strictly better
    bound. This is not itself an optimality claim. -/
def lowerSystems (A : RawInput) (ns : List String) : Except String (List Symbolic.Numbered) :=
  match A.readNames ns with
  | .error msg => .error msg
  | .ok ss =>
    if checkRaw A.arcs A.m ss then
      match ss.length with
      | 0 => .ok []
      | k+1 =>
        if H : 0<A.names.size then .ok ((withBudget A k).compress H).compact.systems
        else .error "nonempty sequence on an empty graph"
    else .error "the proposed firing history is not a legal cover"

#print axioms Symbolic.Refute.checkAll_sound
#print axioms checkNoBurn_sound
#print axioms checkOptimal_sound
end BurningVerified.Named
