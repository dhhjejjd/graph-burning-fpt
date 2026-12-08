import RecordRecovery

namespace BurningVerified.Corridors

universe u v
variable {M : Type u} {C : Type v} (G : Corridors M C)
open Corridors

/-- Procedure that returns all dependent results, or rejects. -/
def allFin {F : Fin n → Type u} (get : (i : Fin n) → Option (F i)) :
    Option ((i : Fin n) → F i) := by
  induction n with
  | zero => exact some (fun i => Fin.elim0 i)
  | succ n ih =>
    exact do
      let head ← get 0
      let tail ← ih (fun i => get i.succ)
      pure (Fin.cases head tail)

theorem routeAppend {a b c : M} {d z : Nat}
    (x : G.MarkerRoute a b d) (y : G.MarkerRoute b c z) :
    G.MarkerRoute a c (d+z) := by
  induction x with
  | done => simpa using y
  | via e W ih => simpa [Nat.add_assoc] using MarkerRoute.via (a:=G.left e) e (ih y)
  | back e W ih => simpa [Nat.add_assoc] using MarkerRoute.back (a:=G.right e) e (ih y)

structure Route (a b : M) where
  len : Nat
  proof : G.MarkerRoute a b len

def Route.join {G : Corridors M C} {a b c : M} (p : Route G a b) (q : Route G b c) :
    Route G a c := ⟨p.len+q.len,routeAppend G p.proof q.proof⟩

def better {A : Type u} (key : A → Nat) : Option A → Option A → Option A
  | none, b => b
  | a, none => a
  | some a, some b => if key a ≤ key b then some a else some b

def oneRoute [DecidableEq M] (a b : M) (e : C) : Option (Route G a b) :=
  if H : G.left e=a ∧ G.right e=b then
    some ⟨G.len e, by
      have P := MarkerRoute.via (G:=G) (a:=a) e (MarkerRoute.done (G.right e))
      simpa [← H.1,← H.2] using P⟩
  else if H : G.right e=a ∧ G.left e=b then
    some ⟨G.len e, by
      have P := MarkerRoute.back (G:=G) (a:=a) e (MarkerRoute.done (G.left e))
      simpa [← H.1,← H.2] using P⟩
  else none

def direct [DecidableEq M] (edges : List C) (a b : M) : Option (Route G a b) :=
  if H : a=b then some ⟨0,by subst b; exact MarkerRoute.done a⟩
  else edges.foldl (fun best e => better Route.len best (oneRoute G a b e)) none

abbrev Table := (a b : M) → Option (Route G a b)

def extendTable (table : G.Table) (mid a b : M) : Option (Route G a b) :=
  better Route.len (table a b) (do
    let l ← table a mid
    let r ← table mid b
    pure (l.join r))

def routeTable [DecidableEq M] (marks : List M) (edges : List C) : G.Table :=
  marks.foldl (fun T mid => G.extendTable T mid) (G.direct edges)

structure PackedRoute {h : Nat} (G : Corridors (Fin h) C) where
  a : Fin h
  b : Fin h
  p : Route G a b

abbrev Cached {h : Nat} (G : Corridors (Fin h) C) :=
  Vector (Vector (Option (PackedRoute G)) h) h

/-- Store each stage as data, rather than storing a closure. -/
@[noinline] def makeCache {h : Nat} (G : Corridors (Fin h) C) (T : G.Table) : G.Cached :=
  Vector.ofFn (fun a => Vector.ofFn (fun b => (T a b).map (fun p => ⟨a,b,p⟩)))

def lookupCache {h : Nat} (G : Corridors (Fin h) C) (rows : G.Cached) : G.Table :=
  fun a b => do
    let cell ← rows[a][b]
    if H : cell.a=a then
      if J : cell.b=b then
        some (cast (congrArg₂ (fun i j => Route G i j) H J) cell.p)
      else none
    else none

theorem memoTable_exact {h : Nat} (G : Corridors (Fin h) C) (T : G.Table) :
    G.lookupCache (G.makeCache T)=T := by
  funext a b
  simp only [lookupCache,makeCache,Vector.getElem_ofFn,Fin.eta]
  cases E : T a b <;> simp [E]

def cachedData {h : Nat} (G : Corridors (Fin h) C) (edges : List C) : G.Cached :=
  (List.finRange h).foldl (fun rows mid =>
    G.makeCache (G.extendTable (G.lookupCache rows) mid))
    (G.makeCache (G.direct edges))

#print axioms memoTable_exact

inductive Home where
  | mark (i : M)
  | inside (e : C) (x : Nat) (inside : x<G.len e)

def Home.loc {G : Corridors M C} : Home G → G.Vertex
  | .mark i => .inl i
  | .inside e x _ => G.site e x

structure Access (v : G.Vertex) (a : M) : Type _ where
  cost : Nat
  proof : G.ToMark v a cost

def Home.access {G : Corridors M C} (T : G.Table) (h : Home G) (a : M) :
    Option (Access G h.loc a) :=
  match h with
  | .mark i => do
    let p ← T i a
    pure ⟨p.len,ToMark.mark p.proof⟩
  | .inside e x hx =>
    better Access.cost
      (do let p ← T (G.left e) a
          pure ⟨x+p.len,ToMark.left e x hx.le p.proof⟩)
      (do let p ← T (G.right e) a
          pure ⟨G.len e-x+p.len,ToMark.right e x hx.le p.proof⟩)

structure Source where
  r : Nat
  home : Home G

def Source.toRecord {G : Corridors M C} (s : Source G) : G.Record :=
  .fixed s.r s.home.loc

structure Chunk (C : Type v) where
  e : C
  a : Nat
  b : Nat
  start : Nat
  short : Option Nat

def Chunk.toRecord {G : Corridors M C} (K : Chunk C) : G.Record :=
  match K.short with
  | none => .run K.e K.start K.a (K.b+1-K.a)
  | some n => .fixed K.a (G.site K.e (K.start+n/2))

def records (ss : List (Source G)) (blocks : List (Chunk C)) : List G.Record :=
  (ss.map Source.toRecord ++ blocks.map Chunk.toRecord).mergeSort (fun a b => decide (a.lo≤b.lo))

theorem mem_source {ss : List (Source G)} {blocks : List (Chunk C)} {s : Source G}
    (H : s∈ss) : s.toRecord∈G.records ss blocks := by
  exact (List.mem_mergeSort).2 (List.mem_append_left _ (List.mem_map_of_mem H))

theorem mem_chunk {ss : List (Source G)} {blocks : List (Chunk C)} {c : Chunk C}
    (H : c∈blocks) : c.toRecord∈G.records ss blocks := by
  exact (List.mem_mergeSort).2 (List.mem_append_right _ (List.mem_map_of_mem H))

structure MarkCert (m : Nat) (L : List G.Record) (a : M) : Type _ where
  sound : ∃ (r d : Nat) (s : G.Vertex), r<m ∧ Record.fixed r s ∈ L ∧
    G.ToMark s a d ∧ d≤r

def markCert (T : G.Table) (m : Nat) (ss : List (Source G)) (blocks : List (Chunk C))
    (a : M) : Option (MarkCert G m (G.records ss blocks) a) :=
  ss.attach.findSome? fun ⟨s,H⟩ => do
    let A ← s.home.access T a
    if R : s.r<m ∧ A.cost≤s.r then
      pure ⟨⟨s.r,A.cost,s.home.loc,R.1,G.mem_source H,A.proof,R.2⟩⟩
    else none

structure Span (m : Nat) (L : List G.Record) (e : C) (side : Bool) where
  w : Nat
  sound : G.RawSide m L e side w

def viaEnd (T : G.Table) (m : Nat) (L : List G.Record)
    (s : Source G) (src : s.toRecord∈L) (e : C) (side : Bool) : Option (Span G m L e side) := do
  let A ← s.home.access T (G.endMark e side)
  if H : s.r<m ∧ A.cost≤s.r then
    let w := min (G.len e-1) (s.r-A.cost)
    pure ⟨w,RawSide.routed H.1 src A.proof (by have F := min_le_right (G.len e-1) (s.r-A.cost); omega)⟩
  else none

def viaDirect [DecidableEq C] (m : Nat) (L : List G.Record) (s : Source G)
    (src : s.toRecord∈L) (e : C) (side : Bool) : Option (Span G m L e side) := by
  rcases s with ⟨r,h⟩
  cases h with
  | mark a => exact none
  | inside c x X =>
    exact if eq : c=e then (by
      subst c
      let z := if side then G.len e-x else x
      by_cases H : r<m ∧ z≤r
      · let w := min (G.len e-1) (z+r)
        have Z : z≤G.len e := by cases side <;> simp [z] <;> omega
        have E : G.oriented e side z = G.site e x := by
          cases side
          · rfl
          · change G.site e (G.len e-(G.len e-x))=G.site e x
            congr 1
            omega
        exact some ⟨w,RawSide.direct H.1 Z (by simpa [E,Source.toRecord,Home.loc] using src)
          H.2 (min_le_right _ _)⟩
      · exact none) else none

def chooseSpan {m : Nat} {L : List G.Record} {e : C} {side : Bool}
    (a : Span G m L e side) (opt : Option (Span G m L e side)) : Span G m L e side :=
  match opt with
  | none => a
  | some b => if a.w≤b.w then b else a

def spanStep [DecidableEq C] (T : G.Table) (m : Nat) (ss : List (Source G))
    (blocks : List (Chunk C)) (e : C) (side : Bool)
    (best : Span G m (G.records ss blocks) e side) (row : {s // s∈ss}) :
    Span G m (G.records ss blocks) e side :=
  G.chooseSpan (G.chooseSpan best (G.viaEnd T m _ row.val (G.mem_source row.prop) e side))
    (G.viaDirect m _ row.val (G.mem_source row.prop) e side)

def span [DecidableEq C] (T : G.Table) (m : Nat) (ss : List (Source G))
    (blocks : List (Chunk C)) (e : C) (side : Bool) :
    Span G m (G.records ss blocks) e side :=
  ss.attach.foldl (G.spanStep T m ss blocks e side) ⟨0,RawSide.zero⟩

end BurningVerified.Corridors
