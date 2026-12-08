import NamedAuto
import LeafBoundary

namespace BurningVerified.DartCorridors
open scoped BigOperators
variable {n : ℕ} {E : Fin n → Fin n → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

theorem markRows_count : (markRows M).length=M.marked.card := by
  have H := Fintype.card_congr (markerIndex M)
  simpa using H

noncomputable def execOrientations (ir : ∀ v, ¬E v v) :
    ExecChain M sym ⊕ ExecChain M sym ≃ M.StartDart := by
  let f : ExecChain M sym ⊕ ExecChain M sym → M.StartDart :=
    Sum.elim Subtype.val (fun e => M.opposite sym e.val)
  apply Equiv.ofBijective f
  constructor
  · rintro (a | a) (b | b) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change a.val = M.opposite sym b.val at eq
      exact False.elim (M.ordered_never_both_kept sym (rankStart M) b.val b.property (eq ▸ a.property))
    · change M.opposite sym a.val = b.val at eq
      exact False.elim (M.ordered_never_both_kept sym (rankStart M) a.val a.property (eq.symm ▸ b.property))
    · have E' := congrArg (M.opposite sym) eq
      change M.opposite sym (M.opposite sym a.val)=M.opposite sym (M.opposite sym b.val) at E'
      rw [M.opposite_opposite,M.opposite_opposite] at E'
      exact congrArg Sum.inr (Subtype.ext E')
  · intro a
    by_cases H : M.ordered_Keeps sym (rankStart M) a
    · exact ⟨Sum.inl ⟨a,H⟩,rfl⟩
    · exact ⟨Sum.inr ⟨M.opposite sym a,M.ordered_opposite_keeps sym (rankStart M)
        (rankStart_inj M) a H ir⟩,M.opposite_opposite sym a⟩

theorem chainRows_count (ir : ∀ v, ¬E v v) :
    2*(chainRows M sym).length=∑ v ∈ M.marked, (neighbors E v).card := by
  have H := Fintype.card_congr (execOrientations M sym ir)
  have Q := Fintype.card_congr (chainIndex M sym)
  have C := Fintype.card_congr M.markerPorts
  rw [Fintype.card_sum] at H
  rw [Fintype.card_fin] at Q
  rw [Fintype.card_sigma] at C
  simp only [Fintype.card_coe] at C
  change Fintype.card M.StartDart = ∑ a : ↥M.marked, (neighbors E a.val).card at C
  rw [Finset.sum_coe_sort M.marked (fun v => (neighbors E v).card)] at C
  omega

theorem markExec_subset (sym : Std.Symm E) (a : Fin n) (connected : ∀ v, Reaches E v a) :
    (markExec E).marked ⊆ canonicalMarks E (rootExec E a) := by
  intro v V
  rcases (markExec_exact E sym v).mp V with D|⟨_,R⟩
  · simp [canonicalMarks,D]
  · have N := rootExec_coherent E sym (connected v)
    rw [← N,← R]
    exact anchor_mem E v

#print axioms chainRows_count
end BurningVerified.DartCorridors

namespace BurningVerified.Named
open Corridors DartCorridors LeafBounds HistoryIO
open scoped BigOperators

def RawInput.simpleGraph (A : RawInput) : SimpleGraph (Fin A.names.size) where
  Adj := A.edge
  symm := A.symm
  loopless := ⟨A.irrefl⟩

theorem RawInput.compress_card (A : RawInput) (H : 0<A.names.size) :
    (A.compress H).compact.net.numberVertices=A.names.size := by
  let G := (A.compress H).compact.net
  have V := Fintype.card_congr (A.autoEquiv H)
  rw [Corridors.card_vertex,Fintype.card_fin,Fintype.card_fin] at V
  change G.numberVertices=A.names.size
  unfold Corridors.numberVertices
  rw [← V]
  congr 1

theorem RawInput.compress_bounds (A : RawInput) (H : 0<A.names.size)
    (conn : A.simpleGraph.Connected) :
    (A.compress H).compact.h ≤ markBound (maxLeaves A.simpleGraph) ∧
    2*(A.compress H).compact.c ≤ portBound (maxLeaves A.simpleGraph) := by
  let G := A.simpleGraph
  let d : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  have Inst : A.edgeDec = d := by funext u v; exact Subsingleton.elim _ _
  change (markRows A.marking).length ≤ markBound (maxLeaves G) ∧
    2*(chainRows A.marking A.symm).length ≤ portBound (maxLeaves G)
  rw [markRows_count,chainRows_count _ _ A.irrefl]
  let a : Fin A.names.size := ⟨0,H⟩
  have I : A.marking.marked ⊆ @canonicalMarks _ _ _ G.Adj d (rootExec A.edge a) := by
    have C := markExec_subset A.symm a (connected_at G conn a)
    change A.marking.marked ⊆ @canonicalMarks _ _ _ G.Adj A.edgeDec (rootExec A.edge a) at C
    have J := congrArg (fun z => @canonicalMarks _ _ _ G.Adj z (rootExec A.edge a)) Inst
    rw [← J]
    exact C
  cases subsingleton_or_nontrivial (Fin A.names.size) with
  | inr nt =>
    let := nt
    obtain ⟨X,Y⟩ := canonical_mark_bounds G conn (rootExec A.edge a) (maxLeaves_upper G)
    refine ⟨(Finset.card_le_card I).trans X,?_⟩
    letI : DecidableRel G.Adj := d
    have Neigh (v : Fin A.names.size) :
        (@DartCorridors.neighbors _ _ A.edge A.edgeDec v).card = G.degree v := by
      have K := congrArg (fun z => (@DartCorridors.neighbors _ _ G.Adj z v).card) Inst
      exact K.trans (neighbor_degree G v)
    simp only [Neigh]
    exact (Finset.sum_le_sum_of_subset I).trans Y
  | inl st =>
    let := st
    have S : ∀ v, (neighbors A.edge v).card=0 := by
      intro v
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u U
      have E := (mem_neighbors A.edge).mp U
      rw [Subsingleton.elim u v] at E
      exact A.irrefl v E
    have J : A.marking.marked.card ≤ 1 :=
      (Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr st)
    refine ⟨J.trans ?_,by simp [S]⟩
    unfold markBound
    omega

#print axioms RawInput.compress_card
#print axioms RawInput.compress_bounds
end BurningVerified.Named
