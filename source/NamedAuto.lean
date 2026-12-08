import NamedIO
import ExecCollapse

namespace BurningVerified.Named
open Corridors ReplayJson HistoryIO DartCorridors

@[instance_reducible] def RawInput.edgeDec (A : RawInput) : DecidableRel A.edge :=
  fun a b => inferInstanceAs (Decidable (HistoryEngine.arcBool A.arcs a b=true))
attribute [instance] RawInput.edgeDec

/-- The inverse is an actual finite search, not a call to classical choice. -/
def findInv {X Y : Type*} [DecidableEq Y] (ls : List X) (full : ∀ x, x∈ls)
    (f : X → Y) (onto : Function.Surjective f) (y : Y) : X :=
  match H : ls.find? (fun x => decide (f x=y)) with
  | some x => x
  | none => False.elim (by
    obtain ⟨a,A⟩ := onto y
    have J : (ls.find? (fun x => decide (f x=y))).isSome :=
      List.find?_isSome.mpr ⟨a,full a,decide_eq_true A⟩
    simp [H] at J)

theorem findInv_apply {X Y : Type*} [DecidableEq Y] (ls : List X) (full : ∀ x, x∈ls)
    (f : X → Y) (onto : Function.Surjective f) (y : Y) :
    f (findInv ls full f onto y)=y := by
  unfold findInv
  split
  · rename_i a A
    exact of_decide_eq_true (List.find?_some (p := fun x => decide (f x=y)) A)
  · rename_i A
    obtain ⟨a,U⟩ := onto y
    have J : (ls.find? (fun x => decide (f x=y))).isSome :=
      List.find?_isSome.mpr ⟨a,full a,decide_eq_true U⟩
    simp [A] at J

def enumEquiv {X Y : Type*} [DecidableEq Y] (ls : List X) (full : ∀ x, x∈ls)
    (f : X → Y) (B : Function.Bijective f) : X ≃ Y :=
  ⟨f,findInv ls full f B.2,
    fun x => B.1 (findInv_apply ls full f B.2 (f x)),
    findInv_apply ls full f B.2⟩

def RawInput.marking (A : RawInput) : Marking A.edge := markExec A.edge

def RawInput.indexed (A : RawInput) :=
  indexedGraph A.marking A.symm

theorem edgeSpecNoLoop {h c : ℕ} (G : Corridors (Fin h) (Fin c))
    (ir : ∀ a, ¬ G.Edge a a) (e : Fin c) (L : G.len e=1) :
    G.left e≠G.right e := by
  intro E
  have W : G.Edge (G.site e 0) (G.site e (0+1)) :=
    Edge.fwd e 0 (G.pos e)
  have R : G.site e (0+1) = .inl (G.right e) := by
    change G.site e 1 = _
    exact (congrArg (G.site e) L.symm).trans (G.site_end e)
  rw [G.site_zero,R,E] at W
  exact ir _ W

theorem RawInput.indexed_irrefl (A : RawInput) (x : A.indexed.Vertex) : ¬A.indexed.Edge x x := by
  intro E
  exact A.irrefl _ ((indexedProject_bijEdges A.marking A.symm A.irrefl
    (markExec_cover A.edge)).2 x x |>.mp E)

def RawInput.compactAuto (A : RawInput) (H : 0<A.names.size) : GraphInput :=
  ⟨_,_,fun e => ⟨A.indexed.left e,A.indexed.right e,A.indexed.len e,
      A.indexed.pos e,edgeSpecNoLoop A.indexed A.indexed_irrefl e⟩,
    ⟨0,markRows_pos A.marking (markExec_cover A.edge) H⟩,A.m⟩

theorem RawInput.compactAuto_net (A : RawInput) (H : 0<A.names.size) :
    (A.compactAuto H).net=A.indexed := rfl

def RawInput.autoEquiv (A : RawInput) (H : 0<A.names.size) : (A.compactAuto H).net.Vertex ≃ Fin A.names.size :=
  enumEquiv A.indexed.explicitVertices A.indexed.mem_explicitVertices
    (indexedProject A.marking A.symm)
    (indexedProject_bijEdges A.marking A.symm A.irrefl (markExec_cover A.edge)).1

theorem RawInput.autoEquiv_edges (A : RawInput) (H : 0<A.names.size)
    (x y : (A.compactAuto H).net.Vertex) :
    (A.compactAuto H).net.Edge x y ↔ A.edge (A.autoEquiv H x) (A.autoEquiv H y) :=
  (indexedProject_bijEdges A.marking A.symm A.irrefl (markExec_cover A.edge)).2 x y

/-- Total compression on valid nonempty input. The equivalence certificate is
    generated, not supplied by the caller or guessed by an external tool. -/
def RawInput.compress (A : RawInput) (H : 0<A.names.size) : Compression A where
  compact := A.compactAuto H
  budget := rfl
  f := (A.autoEquiv H).symm
  iso := by
    apply (isoCheck_iff _ _ _).mpr
    refine ⟨(A.autoEquiv H).symm.bijective,?_⟩
    intro a b
    change A.edge a b ↔ _
    simpa using (A.autoEquiv_edges H ((A.autoEquiv H).symm a) ((A.autoEquiv H).symm b)).symm

theorem RawInput.compress_complete (A : RawInput) (H : 0<A.names.size) :
    (∃ M, (A.compress H).compact.accept M=true) ↔
      ∃ t≤A.m, ∃ hs, Legal A.edge t hs ∧ ∀ v, Burned A.edge t hs v :=
  (A.compress H).model_iff

theorem RawInput.compress_names_valid (A : RawInput) (H : 0<A.names.size)
    (M : ModelCert) (limit : ℕ) (ns : List String) (R : (A.compress H).modelHistory M limit=.ok ns) :
    A.checkNames ns=true :=
  (A.compress H).modelHistory_valid M limit ns R

#print axioms RawInput.compress
#print axioms RawInput.compress_complete
#print axioms RawInput.compress_names_valid
end BurningVerified.Named
