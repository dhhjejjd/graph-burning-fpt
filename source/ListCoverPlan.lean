import CorridorHistory
import NormalFormIff

namespace BurningVerified

theorem find_unique {α : Type*} {xs : List α} {p : α → Bool} {a : α}
    (A : a∈xs) (P : p a=true) (U : ∀ b∈xs,p b=true → b=a) : xs.find? p=some a := by
  cases R : xs.find? p with
  | none =>
    have F := List.find?_eq_none.mp R a A
    simp [P] at F
  | some b =>
    rw [U b (List.mem_of_find?_eq_some R) (List.find?_some R)]

namespace Corridors
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c))

structure ListAssignment (ss : List G.Source) (O : Fin c → List (Fin m)) : Prop where
  ready : ∀ s∈ss,s.r<m
  markers : ∀ a, ∃ s∈ss, Ball G.Edge s.r s.home.loc (.inl a)
  contact : ∀ s∈ss, ∃ a, Ball G.Edge s.r s.home.loc (.inl a)
  uniqueSource : ∀ s∈ss, ∀ t∈ss,s.r=t.r → s=t
  avoids : ∀ e i, i∈O e → ∀ s∈ss, s.r≠i.val
  separate : ∀ e f i, i∈O e → i∈O f → e=f
  enough : ∀ e, G.gapLength m ss [] e ≤ ((O e).map capacity).sum
  distinct : ∀ e,(O e).Nodup

/-- List implementation of the center lookup in geometric_form_legal.
    It preserves the actual supplied lists of radii. -/
def assignedCenter (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (O : Fin c → List (Fin m)) (r : ℕ) : G.Vertex :=
  match ss.find? (fun s => s.r == r) with
  | some s => s.home.loc
  | none =>
    if R : r<m then
      let i : Fin m := ⟨r,R⟩
      match (List.finRange c).find? (fun e => (O e).contains i) with
      | none => default
      | some e =>
        match packedCenter i (O e) (G.gapStart m ss [] e) (G.gapLength m ss [] e) with
        | none => default
        | some y => G.site e y
    else default

theorem assignedCenter_special (default : G.Vertex) {ss : List G.Source}
    {O : Fin c → List (Fin m)} (H : G.ListAssignment ss O) (s : G.Source) (S : s∈ss) :
    G.assignedCenter m default ss O s.r=s.home.loc := by
  have K := find_unique (p:=fun a : G.Source => a.r == s.r) S (by simp)
    (fun b B E => H.uniqueSource b B s S (by simpa using E))
  simp [assignedCenter,K]

theorem assignedCenter_ordinary (default : G.Vertex) {ss : List G.Source}
    {O : Fin c → List (Fin m)} (H : G.ListAssignment ss O)
    {e : Fin c} {i : Fin m} (I : i∈O e) {y : ℕ}
    (Y : packedCenter i (O e) (G.gapStart m ss [] e) (G.gapLength m ss [] e)=some y) :
    G.assignedCenter m default ss O i.val=G.site e y := by
  have F : ss.find? (fun s => s.r == i.val)=none := by
    apply List.find?_eq_none.mpr
    intro s S
    simp [H.avoids e i I s S]
  have K := find_unique (p:=fun a => (O a).contains i) (by simp : e∈List.finRange c)
    (List.contains_iff_mem.mpr I) (fun t _ J => H.separate t e i (List.contains_iff_mem.mp J) I)
  simp only [assignedCenter,F,dif_pos i.isLt]
  simp only [K,Y]

def assignedPlan (m : ℕ) (default : G.Vertex) (ss : List G.Source)
    (O : Fin c → List (Fin m)) : ℕ → G.Vertex :=
  fun i => G.assignedCenter m default ss O (m-i-1)

theorem assignedPlan_cover (default : G.Vertex) {ss : List G.Source}
    {O : Fin c → List (Fin m)} (H : G.ListAssignment ss O) :
    HistoryEngine.coversBudget G.Edge m (G.assignedPlan m default ss O) := by
  have Put (s : G.Source) (S : s∈ss) {v : G.Vertex}
      (B : Ball G.Edge s.r s.home.loc v) :
      ∃ i<m, Ball G.Edge (m-i-1) (G.assignedPlan m default ss O i) v := by
    have T := H.ready s S
    refine ⟨m-s.r-1,by omega,?_⟩
    simp only [assignedPlan,show m-(m-s.r-1)-1=s.r by omega,G.assignedCenter_special default H s S]
    exact B
  rintro (a|⟨e,j⟩)
  · obtain ⟨s,S,W⟩ := H.markers a
    exact Put s S W
  · rw [← G.site_inner e j]
    by_cases A : ∃ s∈ss, Ball G.Edge s.r s.home.loc (G.site e (j.val+1))
    · obtain ⟨s,S,W⟩ := A
      exact Put s S W
    let a := G.gapStart m ss [] e
    let n := G.gapLength m ss [] e
    have X := j.isLt
    have K := (G.exact_gap_interval m H.ready H.contact [] e (by omega : j.val+1<G.len e)
      (by omega : 0<j.val+1)).mp A
    change a≤j.val+1 ∧ j.val+1<a+n at K
    have S : a+n≤G.len e := by
      have pos : 0<n := by omega
      unfold a n gapStart gapLength at *
      omega
    obtain ⟨i,I,y,Y,W⟩ := G.packed_cover e (O e) (H.distinct e) a n (j.val+1) (H.enough e) S K.1 K.2
    refine ⟨m-i.val-1,by have := i.isLt; omega,?_⟩
    have T : m-(m-i.val-1)-1=i.val := by have := i.isLt; omega
    simpa only [assignedPlan,T,G.assignedCenter_ordinary default H I Y] using W

#print axioms assignedPlan_cover
end Corridors
end BurningVerified
