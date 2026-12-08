import MarkerContact
import SemanticComplete

namespace BurningVerified.Corridors

variable {h c m : Nat} (G : Corridors (Fin h) (Fin c))

def homeOf : G.Vertex → G.Home
  | .inl a => .mark a
  | .inr ⟨e,x⟩ => .inside e (x.val+1) (by have H := x.isLt; omega)

@[simp] theorem loc_homeOf (v : G.Vertex) : (G.homeOf v).loc=v := by
  rcases v with a | ⟨e,x⟩
  · rfl
  · exact G.site_inner e x

def Covers (B : Fin m → G.Home) : Prop :=
  ∀ v, ∃ i : Fin m, Ball G.Edge i.val (B i).loc v

def InBalls (B : Fin m → G.Home) (S : Finset (Fin m)) (v : G.Vertex) : Prop :=
  ∃ i∈S, Ball G.Edge i.val (B i).loc v

def markerScore (B : Fin m → G.Home) (i : Fin m) (a : Fin h) : Nat :=
  match (B i).access G.solved a with
  | none => 0
  | some p => if p.cost ≤ i.val then i.val-p.cost+1 else 0

theorem score_iff (B : Fin m → G.Home) (i : Fin m) (a : Fin h) (k : Nat) :
    k+1≤G.markerScore B i a ↔ G.EndpointReach (B i) a k i.val := by
  unfold markerScore EndpointReach
  cases E : (B i).access G.solved a with
  | none => simp
  | some p =>
    by_cases H : p.cost ≤ i.val
    · simp [H]; omega
    · simp [H]; omega

structure MaxLeaders (B : Fin m → G.Home) (L : Fin h → Fin m) : Prop where
  max : ∀ a i, G.markerScore B i a ≤ G.markerScore B (L a) a
  positive : ∀ a, 0<G.markerScore B (L a) a

theorem exists_leaders (B : Fin m → G.Home) (H : G.Covers B) :
    ∃ L, G.MaxLeaders B L := by
  classical
  have chooseLeader (a : Fin h) : ∃ j : Fin m,
      (∀ i, G.markerScore B i a≤G.markerScore B j a) ∧ 0<G.markerScore B j a := by
    obtain ⟨i,I⟩ := H (.inl a)
    have P : 0<G.markerScore B i a := by
      obtain ⟨p,E,D⟩ := (G.computed_shortest (B i) a i.val).mp I
      exact (G.score_iff B i a 0).mpr ⟨p,E,by omega⟩
    obtain ⟨j,_,J⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun i => G.markerScore B i a) ⟨i, Finset.mem_univ _⟩
    exact ⟨j,fun k => J k (Finset.mem_univ _),P.trans_le (J i (Finset.mem_univ _))⟩
  choose L HL using chooseLeader
  exact ⟨L,⟨fun a => (HL a).1,fun a => (HL a).2⟩⟩

def specials (L : Fin h → Fin m) : Finset (Fin m) :=
  Finset.univ.image L

theorem specials_size (L : Fin h → Fin m) : (specials L).card≤h := by
  simpa [specials] using
    (Finset.card_image_le (s:=(Finset.univ : Finset (Fin h))) (f:=L))

theorem leader_route {B : Fin m → G.Home} {L : Fin h → Fin m}
    (H : G.MaxLeaders B L) {a : Fin h} {i : Fin m} {k : Nat}
    (R : G.EndpointReach (B i) a k i.val) :
    G.EndpointReach (B (L a)) a k (L a).val :=
  (G.score_iff B (L a) a k).mp ((G.score_iff B i a k).mpr R |>.trans (H.max a i))

theorem leaders_cover_marks {B : Fin m → G.Home} {L : Fin h → Fin m}
    (H : G.MaxLeaders B L) (a : Fin h) : G.InBalls B (specials L) (.inl a) := by
  obtain ⟨p,E,P⟩ := (G.score_iff B (L a) a 0).mp (H.positive a)
  exact ⟨L a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,
    p.cost,by omega,G.toMark_sound p.proof⟩

theorem special_touches {B : Fin m → G.Home} {L : Fin h → Fin m}
    (H : G.MaxLeaders B L) {i : Fin m} (I : i∈specials L) :
    ∃ a, Ball G.Edge i.val (B i).loc (.inl a) := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp I
  obtain ⟨p,E,P⟩ := (G.score_iff B (L a) a 0).mp (H.positive a)
  exact ⟨a,p.cost,by omega,G.toMark_sound p.proof⟩

def homeCorridor : G.Home → Option (Fin c)
  | .mark _ => none
  | .inside e _ _ => some e

def ordinary (B : Fin m → G.Home) (S : Finset (Fin m)) (e : Fin c) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i∉S ∧ G.homeCorridor (B i)=some e)

theorem ordinary_avoids (B : Fin m → G.Home) (S : Finset (Fin m)) (e : Fin c) :
    Disjoint (G.ordinary B S e) S := by
  apply Finset.disjoint_left.mpr
  intro i A H
  exact (Finset.mem_filter.mp A).2.1 H

theorem ordinary_separate (B : Fin m → G.Home) (S : Finset (Fin m))
    {e f : Fin c} (N : e≠f) :
    Disjoint (G.ordinary B S e) (G.ordinary B S f) := by
  apply Finset.disjoint_left.mpr
  intro i E F
  have A := (Finset.mem_filter.mp E).2.2
  have B' := (Finset.mem_filter.mp F).2.2
  exact N (Option.some.inj (A.symm.trans B'))

theorem residual_direct {B : Fin m → G.Home} {L : Fin h → Fin m}
    (H : G.MaxLeaders B L) (cover : G.Covers B) (e : Fin c) (x : Nat)
    (X : x<G.len e) (N : ¬ G.InBalls B (specials L) (G.site e x)) :
    ∃ i ∈ G.ordinary B (specials L) e, G.SameCorridorReach (B i) e x i.val := by
  obtain ⟨i,W⟩ := cover (G.site e x)
  have notSpecial : i∉specials L := fun J => N ⟨i,J,W⟩
  rcases (G.expanded_three_cases (B i) e x i.val X).mp W with A|R|D
  · obtain ⟨p,E,Q⟩ := G.leader_route H A
    have route : Walk G.Edge (.inl (G.left e)) (G.site e x) x := by
      simpa using G.along e 0 x (by simpa using X.le)
    exact (N ⟨L (G.left e),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
      p.cost+x,Q,(G.toMark_sound p.proof).join route⟩).elim
  · obtain ⟨p,E,Q⟩ := G.leader_route H R
    have End : x+(G.len e-x)=G.len e := by omega
    have route : Walk G.Edge (.inl (G.right e)) (G.site e x) (G.len e-x) := by
      simpa [End] using (G.along e x (G.len e-x) (by omega)).reverse G.edgeSymm
    exact (N ⟨L (G.right e),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
      p.cost+(G.len e-x),Q,(G.toMark_sound p.proof).join route⟩).elim
  · refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,notSpecial,?_⟩,D⟩
    cases A : B i with
    | mark a => simp [SameCorridorReach,A] at D
    | inside f y Y =>
      simp only [SameCorridorReach,A] at D
      simp [A,homeCorridor,D.1]

#print axioms residual_direct
end BurningVerified.Corridors
