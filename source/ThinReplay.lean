import ThinGroup
import HistoryWire

namespace BurningVerified.Symbolic.Thin
open Corridors CapacityList HistoryIO
variable {h c m : ℕ} (G : Corridors (Fin h) (Fin c)) {C : Choice h c (dim G)}

/-- A short corridor has no list of ordinary radii, even on the wire.
    Lookup uses the same filtered order as the matrix's gap columns. -/
def owner (get : Fin (dim G)→List (Fin m)) (e : Fin c) : List (Fin m) :=
  if J : (longIds G).idxOf e<dim G then get ⟨(longIds G).idxOf e,J⟩ else []

theorem owner_get {get : Fin (dim G)→List (Fin m)} {e : Fin c} {i : Fin m}
    (M : i∈owner G get e) :
    ∃ j,edgeAt G j=e ∧ i∈get j := by
  unfold owner at M
  split at M
  · rename_i J
    exact ⟨⟨_,J⟩,List.idxOf_get J,M⟩
  · simp at M

theorem owner_atEdge (get : Fin (dim G)→List (Fin m)) (j : Fin (dim G)) :
    owner G get (edgeAt G j)=get j := by
  have N : (longIds G).Nodup := (List.nodup_finRange c).filter _
  have E : (longIds G).idxOf (edgeAt G j)=j.val := by
    change (longIds G).idxOf ((longIds G)[j.val]'j.isLt)=j.val
    exact N.idxOf_getElem j.val j.isLt
  simp [owner,E,j.isLt,Fin.eta]

theorem owner_short (get : Fin (dim G)→List (Fin m)) {e : Fin c} (H : G.len e≤1) :
    owner G get e=[] := by
  have N : e∉longIds G := fun M => (Nat.not_lt_of_ge H) ((mem_longIds G e).mp M)
  have Z : ¬(longIds G).idxOf e<dim G := fun T => N (List.idxOf_lt_length_iff.mp T)
  simp [owner,Z]

theorem assembled (D : Payload C) (H : PayloadOK G (m:=m) D)
    (HC : C∈choices G) (groups : List (List (Fin m))) (OK : GroupOK G D H groups) :
    G.ListAssignment (decodedSources G D H) (owner G (Compact.groupOwner groups C.order)) := by
  obtain ⟨_,P,_⟩ := choice_arith G HC
  obtain ⟨_,R,X,I,Good,_⟩ := payload_intlayout G D H
  let x := fun i => (D.x i).toNat
  let r := fun i => (D.r i).toNat
  let ss := decodedSources G D H
  let get := Compact.groupOwner groups C.order
  have OL : C.order.length=dim G := by simpa using P.length_eq
  have memOrd (e : Fin (dim G)) : e∈C.order := P.symm.subset (List.mem_finRange e)
  have OI (e : Fin (dim G)) : C.order.idxOf e<dim G := by
    have M := List.idxOf_lt_length_iff.mpr (memOrd e)
    simpa only [OL] using M
  have O (e : Fin (dim G)) : get e=groups[C.order.idxOf e]'(by rw [OK.length]; exact OI e) := by
    have K : C.order.idxOf e<groups.length := by rw [OK.length]; exact OI e
    exact congrArg (fun (u : Option (List (Fin m))) => u.getD []) (getElem?_pos groups (C.order.idxOf e) K)
  have Split := List.nodup_flatten.mp OK.nodup
  have Members (s : G.Source) : s∈ss ↔ ∃ i, s=⟨r i,homeAt G X i⟩ :=
    decodedSources_mem G D H s
  have Ready (s : G.Source) (S : s∈ss) : s.r<m := by
    obtain ⟨i,rfl⟩ := (Members s).mp S
    exact R i
  have Score (i : Fin C.q) (a : Fin h) :
      0<(layoutScore G C.tag i a).eval (layoutVal x r) ↔
        Ball G.Edge (r i) (homeAt G X i).loc (.inl a) :=
    coverExpr_exact G (layoutVal x r) (C.tag i) (.var (i,false)) (.var (i,true)) (X i) a
  refine ⟨Ready,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨i,E⟩ := Good.1 a
    exact ⟨_,(Members _).mpr ⟨i,rfl⟩,(Score i a).mp E⟩
  · intro s S
    obtain ⟨i,rfl⟩ := (Members s).mp S
    obtain ⟨a,A⟩ := Good.2 i
    exact ⟨a,(Score i a).mp A⟩
  · intro s S t T eq
    obtain ⟨i,rfl⟩ := (Members s).mp S
    obtain ⟨j,rfl⟩ := (Members t).mp T
    obtain rfl : i=j := I eq
    rfl
  · intro e i M s S eq
    obtain ⟨j,_,J⟩ := owner_get G M
    obtain ⟨a,rfl⟩ := (Members s).mp S
    change i∈get j at J
    rw [O j] at J
    exact OK.free i (List.mem_flatten_of_mem (List.getElem_mem _) J)
      (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,Fin.ext eq⟩)
  · intro e f i EI FI
    obtain ⟨a,EA,LL⟩ := owner_get G EI
    obtain ⟨b,E,RR⟩ := owner_get G FI
    change i∈get a at LL
    change i∈get b at RR
    rw [O a] at LL
    rw [O b] at RR
    have Eq : C.order.idxOf a=C.order.idxOf b := by
      rcases lt_trichotomy (C.order.idxOf a) (C.order.idxOf b) with K|K|K
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ K)) LL RR)
      · exact K
      · exact False.elim ((List.disjoint_left.mp ((List.pairwise_iff_getElem.mp Split.2) _ _ _ _ K)) RR LL)
    have AB := (List.idxOf_inj (memOrd a)).mp Eq
    exact EA.symm.trans ((congrArg (edgeAt G) AB).trans E)
  · intro e
    by_cases E : 1<G.len e
    · obtain ⟨j,rfl⟩ := edgeAt_surjective_long G ⟨e,E⟩
      rw [owner_atEdge]
      change G.gapLength m ss [] (edgeAt G j)≤charges (get j)
      have w : gap G C.tag x r j = G.gapLength m ss [] (edgeAt G j) :=
        gapExpr_exact G (layout C.tag) (layoutVal x r) (layout_valid G X) m Ready (edgeAt G j)
      rw [← w]
      exact OK.enough j
    · simp [G.gap_short (m:=m) _ e E]
  · intro e
    by_cases E : 1<G.len e
    · obtain ⟨j,rfl⟩ := edgeAt_surjective_long G ⟨e,E⟩
      rw [owner_atEdge]
      change (get j).Nodup
      rw [O j]
      exact Split.1 _ (List.getElem_mem _)
    · change (owner G get e).Nodup
      rw [owner_short G get (by omega : G.len e≤1)]
      exact List.nodup_nil

/-- An explicit graph expansion budget controls materializing both the graph
    replay and the range of physical radii in the ordinary constructor. -/
def expand (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    Except String (List P.net.Vertex) :=
  if limit<P.net.numberVertices ∨ limit<P.m then .error "expansion limit exceeded"
  else match E : decode P.net P.m M.branch M.values with
  | none => .error "integer model rejected"
  | some D =>
    let H := (decode_valid P.net E).2
    match fullGroups P.net D.2 H with
    | none => .error "ordinary placement failed"
    | some gs =>
      let O := owner P.net (Compact.groupOwner gs D.1.order)
      .ok (P.net.generateFrom P.m
        (P.net.assignedPlan P.m (.inl P.mark0) (decodedSources P.net D.2 H) O))

theorem expand_exact (P : GraphInput) (M : ModelCert) (limit : ℕ) :
    (∃ seq,expand P M limit=.ok seq) ↔
      P.net.numberVertices≤limit ∧ P.m≤limit ∧
        ∃ D, decode P.net P.m M.branch M.values=some D := by
  by_cases A : limit<P.net.numberVertices ∨ limit<P.m
  · rw [expand,if_pos A]
    constructor
    · rintro ⟨_,E⟩
      contradiction
    · rintro ⟨H,K,_⟩
      exact (A.elim (Nat.not_lt_of_ge H) (Nat.not_lt_of_ge K)).elim
  · simp only [expand,if_neg A,show P.net.numberVertices≤limit by omega,
      show P.m≤limit by omega,true_and]
    split
    · rename_i E
      simp [E]
    · rename_i D E
      obtain ⟨T,H⟩ := decode_valid P.net E
      obtain ⟨gs,F,OK⟩ := fullGroups_ok P.net D.2 H (List.mem_of_getElem? T)
      have FF : fullGroups P.net D.2 (decode_valid P.net E).2=some gs := F
      simp [E,FF]

theorem expand_valid (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (J : expand P M limit=.ok seq) :
    P.net.checkHistory P.m seq=true ∧ seq.length≤min P.m P.net.numberVertices := by
  unfold expand at J
  split at J
  · contradiction
  · split at J
    · contradiction
    · rename_i D E
      obtain ⟨T,H⟩ := decode_valid P.net E
      have HC := List.mem_of_getElem? T
      obtain ⟨gs,F,OK⟩ := fullGroups_ok P.net D.2 H HC
      let O := owner P.net (Compact.groupOwner gs D.1.order)
      change (match fullGroups P.net D.2 H with
        | none => .error "ordinary placement failed"
        | some ys => .ok (P.net.generateFrom P.m (P.net.assignedPlan P.m (.inl P.mark0)
            (decodedSources P.net D.2 H) (owner P.net (Compact.groupOwner ys D.1.order))))) =
          Except.ok seq at J
      rw [F] at J
      injection J with X
      subst seq
      have T := assembled P.net D.2 H HC gs OK
      have Cov := P.net.assignedPlan_cover (.inl P.mark0) T
      exact ⟨P.net.generateFrom_ok _ _ Cov,P.net.generateFrom_length _ _ Cov⟩

theorem expand_wire_accepted (P : GraphInput) (M : ModelCert) (limit : ℕ)
    (seq : List P.net.Vertex) (J : expand P M limit=.ok seq) :
    checkWire P limit (wireSeq P.net seq)=true := by
  have R := (expand_exact P M limit).mp ⟨seq,J⟩
  unfold checkWire
  rw [if_neg (Nat.not_lt.mpr R.1),readSeq_wireSeq]
  exact (expand_valid P M limit seq J).1

#print axioms assembled
#print axioms expand_exact
#print axioms expand_wire_accepted
end BurningVerified.Symbolic.Thin
