import BurningSemantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BurningVerified
universe u v

structure Corridors (M : Type u) (C : Type v) where
  left : C → M
  right : C → M
  len : C → Nat
  pos : ∀ c, 0 < len c

namespace Corridors
variable {M : Type u} {C : Type v} (G : Corridors M C)

abbrev Vertex := M ⊕ (Σ c : C, Fin (G.len c - 1))

theorem card_vertex [Fintype M] [Fintype C] :
    Fintype.card G.Vertex = Fintype.card M + ∑ e : C, (G.len e-1) := by
  simp [Vertex, Fintype.card_sigma]


def site (e : C) (x : Nat) : G.Vertex :=
  if hz:x=0 then .inl (G.left e)
  else if h : x<G.len e then .inr ⟨e,⟨x-1,by omega⟩⟩
  else .inl (G.right e)

@[simp] theorem site_zero (e : C) : G.site e 0 = .inl (G.left e) := by simp [site]
@[simp] theorem site_end (e : C) : G.site e (G.len e) = .inl (G.right e) := by
  have H := G.pos e
  simp [site,show G.len e ≠ 0 by omega]

theorem site_inner (e : C) (j : Fin (G.len e-1)) :
    G.site e (j.val+1) = .inr ⟨e,j⟩ := by
  have H := j.isLt
  simp only [site,Nat.succ_ne_zero,ite_false,dif_pos (show j.val+1<G.len e by omega)]
  congr

inductive Edge : G.Vertex → G.Vertex → Prop
  | fwd (e : C) (t : Nat) (H : t<G.len e) : Edge (G.site e t) (G.site e (t+1))
  | bwd (e : C) (t : Nat) (H : t<G.len e) : Edge (G.site e (t+1)) (G.site e t)

theorem edgeSymm : Symmetric G.Edge := by
  intro a b H
  cases H with
  | fwd e t H => exact Edge.bwd e t H
  | bwd e t H => exact Edge.fwd e t H

def innerIndex : G.Vertex → Option Nat
  | .inl _ => none
  | .inr i => some i.2.val

theorem step_ne (e : C) (t : Nat) (lt : t<G.len e)
    (one : G.len e=1 → G.left e ≠ G.right e) :
    G.site e t ≠ G.site e (t+1) := by
  intro H
  have J := congrArg (G.innerIndex) H
  by_cases eq : t=0
  · subst t
    by_cases L : G.len e=1
    · have E : G.site e 1 = Sum.inl (G.right e) := by
        simpa only [L] using G.site_end e
      rw [G.site_zero,E] at H
      exact one L (Sum.inl.inj H)
    · have L' : 1<G.len e := by omega
      simp [site,innerIndex,L'] at J
  · by_cases R : t+1<G.len e
    · simp [site,eq,lt,R,innerIndex] at J
      omega
    · have endEq : t+1=G.len e := by omega
      rw [endEq,G.site_end] at J
      simp [site,eq,lt,innerIndex] at J

theorem edgeIrrefl (noLoop : ∀ e, G.len e=1 → G.left e ≠ G.right e)
    (v : G.Vertex) : ¬ G.Edge v v := by
  intro edge
  have same : ∀ {v w}, G.Edge v w → v=w → False := by
    intro v w H E
    cases H with
    | fwd e t h => exact G.step_ne e t h (noLoop e) E
    | bwd e t h => exact G.step_ne e t h (noLoop e) E.symm
  exact same edge rfl

theorem along (e : C) (x d : Nat) (h : x+d≤G.len e) :
    Walk G.Edge (G.site e x) (G.site e (x+d)) d := by
  induction d generalizing x with
  | zero => exact Walk.nil _
  | succ d ih =>
    have S : x+1+d=x+(d+1) := by omega
    simpa only [S] using Walk.step (Edge.fwd e x (by omega)) (ih (x+1) (by omega))

theorem siteBall (e : C) {x y r : Nat}
    (X : x≤G.len e) (Y : y≤G.len e) (H : x≤y+r) (J : y≤x+r) :
    Ball G.Edge r (G.site e x) (G.site e y) := by
  by_cases ex : x≤y
  · refine ⟨y-x,by omega,?_⟩
    simpa [Nat.add_sub_of_le ex] using G.along e x (y-x) (by omega)
  · have eY : y≤x := by omega
    refine ⟨x-y,by omega,?_⟩
    have P := (G.along e y (x-y) (by omega)).reverse G.edgeSymm
    simpa [Nat.add_sub_of_le eY] using P

/-- Weighted marker routes contain only corridor traversals, not expanded
    lists of one-edge steps. Their weights are verified by construction. -/
inductive MarkerRoute : M → M → Nat → Prop
  | done (v : M) : MarkerRoute v v 0
  | via {a b : M} {d : Nat} (c : C) : MarkerRoute (G.right c) b d →
      MarkerRoute (G.left c) b (G.len c+d)
  | back {a b : M} {d : Nat} (c : C) : MarkerRoute (G.left c) b d →
      MarkerRoute (G.right c) b (G.len c+d)

theorem markerRoute_sound {a b : M} {d : Nat} (W : G.MarkerRoute a b d) :
    Walk G.Edge (.inl a) (.inl b) d := by
  induction W with
  | done a => exact Walk.nil _
  | via c _ ih =>
    have V : Walk G.Edge (.inl (G.left c)) (.inl (G.right c)) (G.len c) := by
      simpa using G.along c 0 (G.len c) (by simp)
    exact V.join ih
  | back c _ ih =>
    have V : Walk G.Edge (.inl (G.right c)) (.inl (G.left c)) (G.len c) := by
      simpa using (G.along c 0 (G.len c) (by simp)).reverse G.edgeSymm
    exact V.join ih

def oriented (e : C) (side : Bool) (t : Nat) : G.Vertex :=
  G.site e (if side then G.len e-t else t)

theorem oriented_forward (e : C) (side : Bool) {t : Nat} (H : t≤G.len e) :
    Walk G.Edge (G.oriented e side 0) (G.oriented e side t) t := by
  cases side
  · simpa [oriented] using G.along e 0 t (by simpa using H)
  · have V := (G.along e (G.len e-t) t (by omega)).reverse G.edgeSymm
    have X : G.len e-t+t = G.len e := by omega
    simpa [oriented,X] using V

theorem orientedBall (e : C) (side : Bool) {x y r : Nat}
    (X : x≤G.len e) (Y : y≤G.len e) (H : x≤y+r) (J : y≤x+r) :
    Ball G.Edge r (G.oriented e side x) (G.oriented e side y) := by
  cases side
  · exact G.siteBall e X Y H J
  · change Ball G.Edge r (G.site e (G.len e-x)) (G.site e (G.len e-y))
    apply G.siteBall e <;> omega

/-- Every nonzero certificate is either an endpoint route or a direct
    interval from a center that has enough radius to touch this side. -/
inductive Side (m : Nat) (plan : Nat → G.Vertex) (e : C) (side : Bool) : Nat → Prop
  | zero : Side m plan e side 0
  | routed (i d w : Nat) (I : i<m)
      (route : Walk G.Edge (plan i) (G.oriented e side 0) d)
      (bound : d+w≤m-i-1) : Side m plan e side w
  | direct (i z w : Nat) (I : i<m) (Z : z≤G.len e)
      (place : plan i = G.oriented e side z)
      (touch : z≤m-i-1) (bound : w≤z+(m-i-1)) : Side m plan e side w

theorem sideCovers {m : Nat} {plan : Nat → G.Vertex} {e : C} {side : Bool} {w : Nat}
    (S : G.Side m plan e side w) {x : Nat} (P : 0<x) (H : x≤w) (X : x≤G.len e) :
    ∃ i<m, Ball G.Edge (m-i-1) (plan i) (G.oriented e side x) := by
  cases S with
  | zero => omega
  | routed i d w I route bound =>
    exact ⟨i,I,d+x,by omega,route.join (G.oriented_forward e side X)⟩
  | direct i z w I Z place touch bound =>
    refine ⟨i,I,?_⟩
    rw [place]
    exact G.orientedBall e side Z X (by omega) (by omega)

def runWidth (lo n : Nat) : Nat := (lo+n)^2-lo^2

theorem runWidth_add (lo n : Nat) :
    runWidth lo (n+1) = 2*(lo+n)+1+runWidth lo n := by
  have H : lo^2≤(lo+n)^2 := Nat.pow_le_pow_left (by omega) _
  have E : (lo+(n+1))^2=(lo+n)^2+2*(lo+n)+1 := by ring
  unfold runWidth
  omega

theorem run_lookup (lo n start x : Nat)
    (A : start≤x) (B : x<start+runWidth lo n) :
    ∃ r, lo≤r ∧ r<lo+n ∧
      start+((lo+n)^2-(r+1)^2)≤x ∧
      x<start+((lo+n)^2-(r+1)^2)+2*r+1 := by
  induction n generalizing start with
  | zero => simp [runWidth] at B; omega
  | succ n ih =>
    rw [runWidth_add] at B
    by_cases H : x < start+2*(lo+n)+1
    · refine ⟨lo+n,by omega,by omega,?_⟩
      have E : (lo+(n+1))^2-(lo+n+1)^2=0 := by
        exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) _)
      rw [E]
      omega
    · obtain ⟨r,R,S,D,F⟩:=ih (start+2*(lo+n)+1) (by omega) (by omega)
      have B' : (r+1)^2≤(lo+n)^2 := Nat.pow_le_pow_left (by omega) _
      have E : (lo+(n+1))^2=(lo+n)^2+2*(lo+n)+1 := by ring
      exact ⟨r,R,by omega,by omega,by omega⟩

theorem tileBall (e : C) (start len r x : Nat)
    (T : start+len≤G.len e) (L : len≤2*r+1) (A : start≤x) (B : x<start+len) :
    Ball G.Edge r (G.site e (start+len/2)) (G.site e x) := by
  apply G.siteBall e <;> omega

inductive Piece (m : Nat) (plan : Nat → G.Vertex) (e : C) : Nat → Nat → Prop
  | short (start len r : Nat) (H : start+len≤G.len e) (R : r<m) (S : len≤2*r+1)
      (place : plan (m-r-1)=G.site e (start+len/2)) : Piece m plan e start len
  | run (start lo n : Nat) (H : start+runWidth lo n≤G.len e) (R : lo+n≤m)
      (place : ∀ r, lo≤r → r<lo+n →
        plan (m-r-1)=G.site e (start+((lo+n)^2-(r+1)^2)+r)) :
      Piece m plan e start (runWidth lo n)

theorem pieceCovers {m : Nat} {plan : Nat → G.Vertex} {e : C} {s n : Nat}
    (T : G.Piece m plan e s n) {x : Nat} (A : s≤x) (B : x<s+n) :
    ∃ i<m, Ball G.Edge (m-i-1) (plan i) (G.site e x) := by
  cases T with
  | short n r H R S place =>
    refine ⟨m-r-1,by omega,?_⟩
    have Eq : m-(m-r-1)-1=r := by omega
    rw [Eq,place]
    exact G.tileBall e s n r x H S A B
  | run lo n H R place =>
    obtain ⟨r,rl,ru,left,right⟩ := run_lookup lo n s x A B
    refine ⟨m-r-1,by omega,?_⟩
    have Eq : m-(m-r-1)-1=r := by omega
    rw [Eq,place r rl ru]
    have K : (r+1)^2≤(lo+n)^2 := Nat.pow_le_pow_left (by omega) _
    have Q : lo^2≤r^2 := Nat.pow_le_pow_left rl _
    have U : (r+1)^2=r^2+2*r+1 := by ring
    have done : s+((lo+n)^2-(r+1)^2)+(2*r+1)≤G.len e := by
      unfold runWidth at H
      omega
    have center : (2*r+1)/2=r := by omega
    simpa only [center] using
      G.tileBall e (s+((lo+n)^2-(r+1)^2)) (2*r+1) r x done le_rfl left (by omega)

inductive Tile (m : Nat) (plan : Nat → G.Vertex) (e : C) : Nat → Nat → Prop
  | empty (s : Nat) : Tile m plan e s 0
  | next {s n k : Nat} : G.Piece m plan e s n → Tile m plan e (s+n) k →
      Tile m plan e s (n+k)

theorem tileCovers {m : Nat} {plan : Nat → G.Vertex} {e : C} {s n : Nat}
    (T : G.Tile m plan e s n) {x : Nat} (A : s≤x) (B : x<s+n) :
    ∃ i<m, Ball G.Edge (m-i-1) (plan i) (G.site e x) := by
  induction T with
  | empty s => omega
  | @next s n k T rest ih =>
    by_cases H : x<s+n
    · exact G.pieceCovers T A H
    · exact ih (by omega) (by omega)

structure Recovery (m : Nat) (plan : Nat → G.Vertex) : Prop where
  marks : ∀ v : M, ∃ i<m, Ball G.Edge (m-i-1) (plan i) (.inl v)
  corridors : ∀ e, ∃ l r,
    G.Side m plan e false l ∧ G.Side m plan e true r ∧
    G.Tile m plan e (l+1) (G.len e-1-l-r)

theorem recovery_covers {m : Nat} {plan : Nat → G.Vertex} (R : G.Recovery m plan) :
    ∀ v, ∃ i<m, Ball G.Edge (m-i-1) (plan i) v := by
  rintro (v | ⟨e,j⟩)
  · exact R.marks v
  · rw [← G.site_inner e j]
    obtain ⟨l,r,L,Rt,T⟩ := R.corridors e
    have J := j.isLt
    let x := j.val+1
    by_cases A : x≤l
    · exact G.sideCovers L (by omega) A (by omega)
    by_cases B : G.len e-x≤r
    · have Q := G.sideCovers Rt (x := G.len e-x)
        (by omega) B (by omega)
      have E : G.oriented e true (G.len e-x)=G.site e x := by
        simp only [oriented,if_true]
        congr 1
        omega
      rwa [E] at Q
    · exact G.tileCovers T (by omega) (by dsimp [x] at *; omega)

theorem recovery_legal {m : Nat} {plan : Nat → G.Vertex} (R : G.Recovery m plan) :
    ∃ t≤m, ∃ h, Legal G.Edge t h ∧ ∀ v, Burned G.Edge t h v :=
  legal_of_cover plan (G.recovery_covers R)

#print axioms markerRoute_sound
#print axioms tileCovers
#print axioms recovery_legal
end Corridors
end BurningVerified
