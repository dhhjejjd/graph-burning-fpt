import CorridorRecovery

namespace BurningVerified.Corridors
universe u v
variable {M : Type u} {C : Type v} (G : Corridors M C)

inductive Record where
  | fixed (r : Nat) (locate : G.Vertex)
  | run (e : C) (start lo count : Nat)

variable {G} in
def Record.lo : G.Record → Nat
  | .fixed r _ => r
  | .run _ _ lo _ => lo

variable {G} in
def Record.hi : G.Record → Nat
  | .fixed r _ => r+1
  | .run _ _ lo n => lo+n

variable {G} in
def Record.loc : G.Record → Nat → G.Vertex
  | .fixed _ locate, _ => locate
  | .run e s lo n, r => G.site e (s+((lo+n)^2-(r+1)^2)+r)

variable {G} in
def Record.has (entry : G.Record) (r : Nat) : Bool :=
  decide (entry.lo≤r ∧ r<entry.hi)

def ByRadius (L : List G.Record) : Prop :=
  L.Pairwise (fun a b => a.hi≤b.lo)

def query (default : G.Vertex) (L : List G.Record) (r : Nat) : G.Vertex :=
  match L.find? (fun c => c.has r) with
  | some c => c.loc r
  | none => default

theorem query_eq (default : G.Vertex) {L : List G.Record} (O : G.ByRadius L)
    {c : G.Record} (H : c∈L) {r : Nat} (A : c.lo≤r) (B : r<c.hi) :
    G.query default L r = c.loc r := by
  induction L with
  | nil => simp at H
  | cons first rest ih =>
    obtain ⟨F,O⟩ := List.pairwise_cons.mp O
    rw [List.mem_cons] at H
    rcases H with rfl | H
    · simp [query,Record.has,A,B]
    · have N : ¬ (first.lo≤r ∧ r<first.hi) := by
        have K := F c H
        omega
      simpa [query,Record.has,N] using ih O H

def planFrom (m : Nat) (default : G.Vertex) (L : List G.Record) (i : Nat) : G.Vertex :=
  G.query default L (m-i-1)

theorem plan_fixed {m r : Nat} (default : G.Vertex) {L : List G.Record}
    (O : G.ByRadius L) {locate : G.Vertex} (H : Record.fixed r locate ∈ L) (R : r<m) :
    G.planFrom m default L (m-r-1)=locate := by
  have E : m-(m-r-1)-1=r := by omega
  unfold planFrom
  rw [E]
  exact G.query_eq default O H (by simp [Record.lo]) (by simp [Record.hi])

theorem plan_run {m r : Nat} (default : G.Vertex) {L : List G.Record}
    (O : G.ByRadius L) {e : C} {s lo n : Nat} (H : Record.run e s lo n ∈ L)
    (A : lo≤r) (B : r<lo+n) (R : lo+n≤m) :
    G.planFrom m default L (m-r-1)=G.site e (s+((lo+n)^2-(r+1)^2)+r) := by
  have E : m-(m-r-1)-1=r := by omega
  unfold planFrom
  rw [E]
  exact G.query_eq default O H A B

/-- A compressed route from a mark or from either end of the home corridor. -/
inductive ToMark : G.Vertex → M → Nat → Prop
  | mark {a b : M} {d : Nat} : G.MarkerRoute a b d → ToMark (.inl a) b d
  | left (e : C) (x : Nat) (X : x≤G.len e) {b : M} {d : Nat} :
      G.MarkerRoute (G.left e) b d → ToMark (G.site e x) b (x+d)
  | right (e : C) (x : Nat) (X : x≤G.len e) {b : M} {d : Nat} :
      G.MarkerRoute (G.right e) b d → ToMark (G.site e x) b (G.len e-x+d)

theorem toMark_sound {s : G.Vertex} {b : M} {d : Nat} (T : G.ToMark s b d) :
    Walk G.Edge s (.inl b) d := by
  cases T with
  | mark R => exact G.markerRoute_sound R
  | left e x X R =>
    have W : Walk G.Edge (G.site e x) (.inl (G.left e)) x := by
      simpa using (G.along e 0 x (by simpa using X)).reverse G.edgeSymm
    exact W.join (G.markerRoute_sound R)
  | right e x X R =>
    have E : x+(G.len e-x)=G.len e := by omega
    have W : Walk G.Edge (G.site e x) (.inl (G.right e)) (G.len e-x) := by
      simpa [E] using G.along e x (G.len e-x) (by omega)
    exact W.join (G.markerRoute_sound R)

def endMark (e : C) (side : Bool) := if side then G.right e else G.left e

theorem orientedZero (e : C) (side : Bool) :
    G.oriented e side 0 = .inl (G.endMark e side) := by cases side <;> simp [oriented,endMark]

inductive RawSide (m : Nat) (L : List G.Record) (e : C) (side : Bool) : Nat → Prop
  | zero : RawSide m L e side 0
  | routed {r d w : Nat} {s : G.Vertex} : r<m → Record.fixed r s ∈ L →
      G.ToMark s (G.endMark e side) d → d+w≤r → RawSide m L e side w
  | direct {r z w : Nat} : r<m → z≤G.len e →
      Record.fixed r (G.oriented e side z) ∈ L → z≤r → w≤z+r → RawSide m L e side w

theorem rawSide_sound {m : Nat} (default : G.Vertex) {L : List G.Record} (O : G.ByRadius L)
    {e : C} {side : Bool} {w : Nat} (S : G.RawSide m L e side w) :
    G.Side m (G.planFrom m default L) e side w := by
  cases S with
  | zero => exact Side.zero
  | @routed r d w s R H T D =>
    have eq : m-(m-r-1)-1=r := by omega
    refine Side.routed (m-r-1) d w (by omega) ?_ (by omega)
    rw [G.plan_fixed default O H R,G.orientedZero]
    exact G.toMark_sound T
  | @direct r z w R Z H T D =>
    have eq : m-(m-r-1)-1=r := by omega
    exact Side.direct (m-r-1) z w (by omega) Z (G.plan_fixed default O H R) (by omega) (by omega)

inductive RawTile (m : Nat) (L : List G.Record) (e : C) : Nat → Nat → Prop
  | empty (s : Nat) : RawTile m L e s 0
  | short {s n r k : Nat} : s+n≤G.len e → n≤2*r+1 → r<m →
      Record.fixed r (G.site e (s+n/2)) ∈ L →
      RawTile m L e (s+n) k → RawTile m L e s (n+k)
  | run {s lo n k : Nat} : s+runWidth lo n≤G.len e → lo+n≤m →
      Record.run e s lo n ∈ L → RawTile m L e (s+runWidth lo n) k →
      RawTile m L e s (runWidth lo n+k)

theorem rawTile_sound {m : Nat} (default : G.Vertex) {L : List G.Record} (O : G.ByRadius L)
    {e : C} {s n : Nat} (T : G.RawTile m L e s n) :
    G.Tile m (G.planFrom m default L) e s n := by
  induction T with
  | empty s => exact Tile.empty s
  | @short s n r k H S R W _ ih =>
    exact Tile.next (Piece.short s n r H R S (G.plan_fixed default O W R)) ih
  | @run s lo n k H R W _ ih =>
    exact Tile.next (Piece.run s lo n H R (fun r A B => G.plan_run default O W A B R)) ih

/-- A checked record cover contains only order, geometry and placement
    witnesses. It does not assume pointwise coverage or a burning schedule. -/
structure RecordCover (m : Nat) (L : List G.Record) : Prop where
  order : G.ByRadius L
  marks : ∀ v : M, ∃ (r d : Nat) (s : G.Vertex), r<m ∧ Record.fixed r s ∈ L ∧
    G.ToMark s v d ∧ d≤r
  corridors : ∀ e, ∃ l r,
    G.RawSide m L e false l ∧ G.RawSide m L e true r ∧
    G.RawTile m L e (l+1) (G.len e-1-l-r)

theorem records_recover {m : Nat} (default : G.Vertex) {L : List G.Record}
    (H : G.RecordCover m L) : G.Recovery m (G.planFrom m default L) := by
  constructor
  · intro v
    obtain ⟨r,d,s,R,M,T,D⟩ := H.marks v
    refine ⟨m-r-1,by omega,?_⟩
    have eq : m-(m-r-1)-1=r := by omega
    rw [eq,G.plan_fixed default H.order M R]
    exact ⟨d,D,G.toMark_sound T⟩
  · intro e
    obtain ⟨l,r,A,B,T⟩ := H.corridors e
    exact ⟨l,r,G.rawSide_sound default H.order A,G.rawSide_sound default H.order B,
      G.rawTile_sound default H.order T⟩

theorem records_burn {m : Nat} (default : G.Vertex) {L : List G.Record}
    (H : G.RecordCover m L) :
    ∃ t≤m, ∃ h, Legal G.Edge t h ∧ ∀ v, Burned G.Edge t h v :=
  G.recovery_legal (G.records_recover default H)

#print axioms query_eq
#print axioms records_burn
end BurningVerified.Corridors
