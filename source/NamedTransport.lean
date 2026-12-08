import BurnTransport
import CorridorHistory

namespace BurningVerified.Named
open Corridors
open HistoryEngine

variable {n h c : ℕ}

/-- Raw vertex labels are addressed by their input positions. An edge row is
    undirected. Its endpoint bounds are enforced by the type. -/
def rawEdge (arcs : List (Fin n × Fin n)) (a b : Fin n) : Prop :=
  arcBool arcs a b = true

def allFinTest (n : ℕ) (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem allFinTest_iff (p : Fin n → Bool) :
    allFinTest n p = true ↔ ∀ a, p a = true := by
  simp [allFinTest,List.all_eq_true]

/-- Check equality of relations, not just that each compressed edge has an
    original counterpart. Surjectivity is checked on the full expanded graph. -/
def isoCheck (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) : Bool :=
  let cs := G.explicitArcs
  allFinTest n (fun a => allFinTest n (fun b =>
    (decide (f a = f b) == decide (a = b)) &&
    (arcBool arcs a b == G.hasArc cs (f a) (f b)))) &&
    G.explicitVertices.all (fun x => (List.finRange n).any (fun a => decide (f a = x)))

theorem isoCheck_iff (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) : isoCheck G arcs f = true ↔
    Function.Bijective f ∧ ∀ a b, rawEdge arcs a b ↔ G.Edge (f a) (f b) := by
  simp only [isoCheck,Bool.and_eq_true,allFinTest_iff,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,List.mem_finRange,true_and]
  constructor
  · rintro ⟨L,R⟩
    refine ⟨⟨?_,fun x => R x (G.mem_explicitVertices x)⟩,?_⟩
    · intro a b E
      have H := (L a b).1
      simpa [E] using H
    · intro a b
      have H := beq_iff_eq.mp (L a b).2
      rw [rawEdge,H,G.hasArc_exact]
  · rintro ⟨⟨I,S⟩,L⟩
    refine ⟨fun a b => ⟨?_,?_⟩,fun x _ => S x⟩
    · have E : (f a = f b) ↔ a = b := ⟨fun H => I H,congrArg f⟩
      simp [E]
    · apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      exact (L a b).trans (G.hasArc_exact _ _).symm

noncomputable def checkedEquiv (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) (H : isoCheck G arcs f = true) : Fin n ≃ G.Vertex :=
  Equiv.ofBijective f ((isoCheck_iff G arcs f).mp H).1

def restoreVertex (G : Corridors (Fin h) (Fin c)) (f : Fin n → G.Vertex)
    (x : G.Vertex) : Option (Fin n) :=
  (List.finRange n).find? (fun a => decide (f a = x))

theorem restoreVertex_eq (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) (H : isoCheck G arcs f = true) (x : G.Vertex) :
    restoreVertex G f x = some ((checkedEquiv G arcs f H).symm x) := by
  unfold restoreVertex
  have S : (checkedEquiv G arcs f H).symm x ∈ List.finRange n := by simp
  have E : f ((checkedEquiv G arcs f H).symm x) = x :=
    (checkedEquiv G arcs f H).apply_symm_apply x
  have A : ((List.finRange n).find? (fun a => decide (f a = x))).isSome :=
    List.find?_isSome.mpr ⟨_,S,decide_eq_true E⟩
  obtain ⟨v,V⟩ := Option.isSome_iff_exists.mp A
  rw [V]
  apply congrArg some
  apply ((isoCheck_iff G arcs f).mp H).1.1
  have Q : decide (f v = x) = true := List.find?_some (p := fun a => decide (f a = x)) V
  exact (of_decide_eq_true Q).trans E.symm

def restore (G : Corridors (Fin h) (Fin c)) (f : Fin n → G.Vertex)
    (xs : List G.Vertex) : Option (List (Fin n)) :=
  xs.mapM (restoreVertex G f)

theorem restore_eq (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) (H : isoCheck G arcs f = true) (xs : List G.Vertex) :
    restore G f xs = some (xs.map (checkedEquiv G arcs f H).symm) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a::xs).mapM _ = _
    unfold restore at ih
    simp [List.mapM_cons,restoreVertex_eq G arcs f H,ih]

theorem stamp_mapHistory {V W : Type*} (f : V → W) (s : List V)
    (t : ℕ) (pre : List (ℕ×V)) :
    stamp t (mapHistory f pre) (s.map f) = mapHistory f (stamp t pre s) := by
  induction s generalizing t pre with
  | nil => rfl
  | cons a s ih =>
    change stamp (t+1) (mapHistory f ((t,a)::pre)) (s.map f) =
        mapHistory f (stamp (t+1) ((t,a)::pre) s)
    exact ih _ _

def checkRaw (arcs : List (Fin n × Fin n)) (m : ℕ) (ss : List (Fin n)) : Bool :=
  HistoryEngine.check (List.finRange n) (arcBool arcs) m ss

theorem checkRaw_iff (arcs : List (Fin n × Fin n)) (m : ℕ) (ss : List (Fin n)) :
    checkRaw arcs m ss = true ↔ ss.length≤m ∧
      Legal (rawEdge arcs) ss.length (stamp 0 [] ss) ∧
      ∀ v, Burned (rawEdge arcs) ss.length (stamp 0 [] ss) v :=
  HistoryEngine.check_iff _ (by simp) _ (fun _ _ => Iff.rfl) m ss

theorem restore_transport (G : Corridors (Fin h) (Fin c)) (arcs : List (Fin n × Fin n))
    (f : Fin n → G.Vertex) (H : isoCheck G arcs f = true) (xs : List G.Vertex)
    (ss : List (Fin n)) (R : restore G f xs = some ss) (m : ℕ) :
    checkRaw arcs m ss = true ↔ G.checkHistory m xs = true := by
  let e := checkedEquiv G arcs f H
  have X : ss = xs.map e.symm := Option.some.inj (R.symm.trans (restore_eq G arcs f H xs))
  have F : ∀ x y, G.Edge x y ↔ rawEdge arcs (e.symm x) (e.symm y) := by
    intro x y
    have E := ((isoCheck_iff G arcs f).mp H).2 (e.symm x) (e.symm y)
    change rawEdge arcs (e.symm x) (e.symm y) ↔ G.Edge (e (e.symm x)) (e (e.symm y)) at E
    simpa using E.symm
  rw [checkRaw_iff,G.checkHistory_iff,X,List.length_map]
  change (_ ∧ Legal _ _ (stamp 0 (mapHistory e.symm []) (xs.map e.symm)) ∧ _) ↔ _
  rw [stamp_mapHistory]
  have T : stamp 0 [] (xs.map e.symm) = mapHistory e.symm (stamp 0 [] xs) :=
    stamp_mapHistory e.symm xs 0 []
  simp only [T]
  apply and_congr_right'
  rw [← legal_iff_equiv e.symm F]
  apply and_congr_right'
  constructor
  · intro C x
    exact (burned_iff_equiv e.symm F _ _ x).mpr (C _)
  · intro C v
    have Y := (burned_iff_equiv e.symm F _ _ (e v)).mp (C (e v))
    simpa using Y

#print axioms isoCheck_iff
#print axioms restore_transport
end BurningVerified.Named
