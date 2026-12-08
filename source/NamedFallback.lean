import NamedIO

namespace BurningVerified.Named
open Lean Corridors ReplayJson HistoryIO
open Symbolic.Compact

/-- Lossless all-marker representation. This is a total fallback, not a
    parameter-preserving compression claim. -/
def fallbackGraph (A : RawInput) (H : 0<A.names.size) : GraphInput :=
  ⟨A.names.size,A.arcs.length,
    fun e =>
      let p := A.arcs.get e
      ⟨p.1,p.2,1,by decide,fun _ =>
        of_decide_eq_true (List.all_eq_true.mp A.loopFree p (List.get_mem A.arcs e))⟩,
    ⟨0,H⟩,A.m⟩

theorem fallbackGraph_len (A : RawInput) (H : 0<A.names.size) (e : Fin A.arcs.length) :
    (fallbackGraph A H).net.len e = 1 := rfl

theorem fallbackGraph_edges (A : RawInput) (H : 0<A.names.size)
    (a b : Fin A.names.size) : A.edge a b ↔
      (fallbackGraph A H).net.Edge (.inl a) (.inl b) := by
  let G : Corridors (Fin A.names.size) (Fin A.arcs.length) := (fallbackGraph A H).net
  have V (e : Fin A.arcs.length) : G.site e 1 = .inl (A.arcs.get e).2 := by
    exact G.site_end e
  constructor
  · simp only [RawInput.edge,rawEdge,HistoryEngine.arcBool,List.any_eq_true,decide_eq_true_eq]
    rintro ⟨p,P,Z⟩
    obtain ⟨k,K⟩ := List.mem_iff_get.mp P
    cases Z with
    | inl L =>
      have F := Edge.fwd (G:=G) k 0 (show 0<G.len k from Nat.zero_lt_one)
      simp only [Nat.zero_add,G.site_zero,V] at F
      change G.Edge (.inl (A.arcs.get k).1) (.inl (A.arcs.get k).2) at F
      rwa [K,L.1,L.2] at F
    | inr L =>
      have F := Edge.bwd (G:=G) k 0 (show 0<G.len k from Nat.zero_lt_one)
      simp only [Nat.zero_add,G.site_zero,V] at F
      change G.Edge (.inl (A.arcs.get k).2) (.inl (A.arcs.get k).1) at F
      rwa [K,L.1,L.2] at F
  · change G.Edge (.inl a) (.inl b) → _
    intro E
    simp only [RawInput.edge,rawEdge,HistoryEngine.arcBool,List.any_eq_true,decide_eq_true_eq]
    have Q : ∃ e : Fin A.arcs.length,
          (A.arcs.get e).1=a ∧ (A.arcs.get e).2=b ∨
            (A.arcs.get e).1=b ∧ (A.arcs.get e).2=a := by
      generalize X : (Sum.inl a : G.Vertex) = x at E
      generalize Y : (Sum.inl b : G.Vertex) = y at E
      cases E with
      | fwd e t T =>
        have T' : t<1 := T
        have J : t=0 := by omega
        subst t
        rw [G.site_zero] at X
        simp only [Nat.zero_add,V] at Y
        exact ⟨e,Or.inl ⟨(Sum.inl.inj X).symm,(Sum.inl.inj Y).symm⟩⟩
      | bwd e t T =>
        have T' : t<1 := T
        have J : t=0 := by omega
        subst t
        simp only [Nat.zero_add,V] at X
        rw [G.site_zero] at Y
        exact ⟨e,Or.inr ⟨(Sum.inl.inj Y).symm,(Sum.inl.inj X).symm⟩⟩
    obtain ⟨e,Z⟩ := Q
    exact ⟨_,List.get_mem A.arcs e,Z⟩

def fallback (A : RawInput) (H : 0<A.names.size) : Compression A where
  compact := fallbackGraph A H
  budget := rfl
  f := Sum.inl
  iso := by
    apply (isoCheck_iff _ _ _).mpr
    refine ⟨⟨fun _ _ => Sum.inl.inj,?_⟩,fallbackGraph_edges A H⟩
    rintro (a | ⟨e,i⟩)
    · exact ⟨a,rfl⟩
    · exact Fin.elim0 i

/-- A rejected suggested compression does not prevent use of the checked
    pipeline on a nonempty original graph. Keep the status separately. -/
def selectCompression (A : RawInput) (H : 0<A.names.size) (J : Json) :
    Compression A × Bool :=
  match readCompression A J with
  | .ok C => (C,true)
  | .error _ => (fallback A H,false)

theorem selectCompression_iff (A : RawInput) (H : 0<A.names.size) (J : Json) :
    (∃ M, (selectCompression A H J).1.compact.accept M=true) ↔
      ∃ t≤A.m, ∃ hs, Legal A.edge t hs ∧ ∀ v, Burned A.edge t hs v :=
  (selectCompression A H J).1.model_iff

#print axioms fallback
#print axioms selectCompression_iff
end BurningVerified.Named
