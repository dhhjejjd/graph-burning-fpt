import DartExec
import RankedCollapse
import ReachExec
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace BurningVerified.DartCorridors
open Corridors
open scoped Function
variable {n : ℕ}
variable {E : Fin n → Fin n → Prop} [DecidableRel E]
variable (M : Marking E) (sym : Std.Symm E)

def enumSub {α : Type*} [DecidableEq α] (l : List α) (p : α → Prop) [DecidablePred p] :
    List {a // p a} :=
  (l.filterMap (fun a => if h : p a then some ⟨a,h⟩ else none)).dedup

theorem mem_enumSub {α : Type*} [DecidableEq α] (l : List α) (p : α → Prop) [DecidablePred p]
    (a : {x // p x}) : a∈enumSub l p ↔ a.val∈l := by
  simp only [enumSub,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨x,X,H⟩
    split at H
    · exact (congrArg Subtype.val (Option.some.inj H)) ▸ X
    · contradiction
  · intro H
    exact ⟨a.val,H,by simp [a.property]⟩

theorem nodup_enumSub {α : Type*} [DecidableEq α] (l : List α) (p : α → Prop) [DecidablePred p] :
    (enumSub l p).Nodup := List.nodup_dedup _

def markRows : List M.Marker := enumSub (List.finRange n) (·∈M.marked)
theorem mem_markRows (a : M.Marker) : a∈markRows M :=
  (mem_enumSub _ _ a).mpr (by simp)
def markerIndex : Fin (markRows M).length ≃ M.Marker :=
  List.Nodup.getEquivOfForallMemList _ (nodup_enumSub _ _) (mem_markRows M)

def dartRows : List (Dart E) :=
  enumSub ((List.finRange (n*n)).map finProdFinEquiv.symm) (fun a => E a.1 a.2)
theorem mem_dartRows (a : Dart E) : a∈dartRows (E:=E) := by
  apply (mem_enumSub _ _ a).mpr
  exact List.mem_map.mpr ⟨finProdFinEquiv a.val,by simp,Equiv.symm_apply_apply _ _⟩

def rankDart (a : Dart E) : ℕ := (finProdFinEquiv a.val).val
def rankStart (a : M.StartDart) : ℕ := rankDart a.val

theorem rankStart_inj : Function.Injective (rankStart M) := by
  intro a b H
  exact Subtype.ext (Subtype.ext (finProdFinEquiv.injective (Fin.ext H)))

def execLen (a : M.StartDart) : ℕ :=
  (M.execSpan sym (List.finRange n) a).getD 1

theorem execLen_eq (a : M.StartDart) : execLen M sym a=M.len sym a := by
  have H : ∀ v : Fin n, v∈List.finRange n := by simp
  unfold execLen
  rw [M.execSpan_eq sym _ H]
  rfl

def execAt (a : M.StartDart) (k : ℕ) : Dart E :=
  (M.execAdvance sym (List.finRange n))^[k] a.val

theorem execAt_eq (a : M.StartDart) (k : ℕ) : execAt M sym a k=M.dartAt sym a k := by
  rw [execAt,M.execAdvance_eq sym _ (by simp)]
  rfl

def execOpposite (a : M.StartDart) : Dart E :=
  (execAt M sym a (execLen M sym a-1)).rev sym

theorem execOpposite_eq (a : M.StartDart) : execOpposite M sym a=(M.opposite sym a).val := by
  rw [execOpposite,execLen_eq,execAt_eq]
  rfl

instance orderedKeepDec (a : M.StartDart) :
    Decidable (M.ordered_Keeps sym (rankStart M) a) :=
  decidable_of_iff (rankStart M a < rankDart (execOpposite M sym a)) (by
    rw [execOpposite_eq]
    rfl)

def startRows : List M.StartDart := enumSub (dartRows (E:=E)) (fun a => a.src∈M.marked)
theorem mem_startRows (a : M.StartDart) : a∈startRows M :=
  (mem_enumSub _ _ a).mpr (mem_dartRows a.val)

abbrev ExecChain := M.ordered_Chain sym (rankStart M)
def chainRows : List (ExecChain M sym) :=
  enumSub (startRows M) (M.ordered_Keeps sym (rankStart M))
theorem mem_chainRows (a : ExecChain M sym) : a∈chainRows M sym :=
  (mem_enumSub _ _ a).mpr (mem_startRows M a.val)
def chainIndex : Fin (chainRows M sym).length ≃ ExecChain M sym :=
  List.Nodup.getEquivOfForallMemList _ (nodup_enumSub _ _) (mem_chainRows M sym)

def execCollapsed : Corridors M.Marker (ExecChain M sym) where
  left e := ⟨e.val.val.src,e.val.property⟩
  right e := ⟨(execAt M sym e.val (execLen M sym e.val)).src,by
    rw [execLen_eq,execAt_eq]
    exact M.hitAt_end sym e.val⟩
  len e := execLen M sym e.val
  pos e := by rw [execLen_eq]; exact M.len_pos sym e.val

theorem execCollapsed_eq :
    execCollapsed M sym=M.ordered_collapsed sym (rankStart M) := by
  unfold execCollapsed Marking.ordered_collapsed
  congr 1
  · funext e
    apply Subtype.ext
    change (execAt M sym e.val (execLen M sym e.val)).src = _
    rw [execLen_eq,execAt_eq]
  · funext e
    exact execLen_eq M sym e.val

def evalProject (G : Corridors M.Marker (ExecChain M sym)) : G.Vertex → Fin n
  | .inl a => a.val
  | .inr ⟨e,i⟩ => (execAt M sym e.val (i.val+1)).src

theorem evalProject_bijEdges (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) :
    let G := execCollapsed M sym
    Function.Bijective (evalProject M sym G) ∧
      ∀ x y, G.Edge x y ↔ E (evalProject M sym G x) (evalProject M sym G y) := by
  dsimp only
  rw [execCollapsed_eq]
  have Q : evalProject M sym (M.ordered_collapsed sym (rankStart M)) =
      M.ordered_project sym (rankStart M) := by
    funext x
    rcases x with (a|⟨e,i⟩)
    · rfl
    · exact congrArg Dart.src (execAt_eq M sym e.val (i.val+1))
  rw [Q]
  exact ⟨⟨M.ordered_project_injective _ _,M.ordered_project_surjective _ _
      (rankStart_inj M) ir cover⟩,M.ordered_adjacency_iff _ _ (rankStart_inj M) ir cover⟩

def indexedGraph : Corridors (Fin (markRows M).length) (Fin (chainRows M sym).length) :=
  (execCollapsed M sym).reindex (markerIndex M) (chainIndex M sym)

def indexedProject : (indexedGraph M sym).Vertex → Fin n :=
  fun x => evalProject M sym _ ((execCollapsed M sym).reindexVertex (markerIndex M) (chainIndex M sym) x)

theorem indexedProject_bijEdges (ir : ∀ v, ¬E v v) (cover : M.CoversComponents) :
    Function.Bijective (indexedProject M sym) ∧
      ∀ x y, (indexedGraph M sym).Edge x y ↔ E (indexedProject M sym x) (indexedProject M sym y) := by
  obtain ⟨A,B⟩ := evalProject_bijEdges M sym ir cover
  let G := execCollapsed M sym
  let f := G.reindexVertex (markerIndex M) (chainIndex M sym)
  refine ⟨A.comp f.bijective,fun x y => ?_⟩
  exact (G.reindex_edge _ _ x y).trans (B (f x) (f y))

theorem markRows_pos (cover : M.CoversComponents) (hn : 0<n) : 0<(markRows M).length := by
  obtain ⟨a,A,_⟩ := cover ⟨0,hn⟩
  exact List.length_pos_of_mem (mem_markRows M ⟨a,A⟩)

#print axioms indexedProject_bijEdges
#print axioms markRows_pos
end BurningVerified.DartCorridors
