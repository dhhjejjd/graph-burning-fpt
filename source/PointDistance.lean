import ExpandedShortest

namespace BurningVerified.Corridors
variable {h c : Nat} (G : Corridors (Fin h) (Fin c))

abbrev solved : G.Table := G.lookupCache (G.cachedData (List.finRange c))

def markCap (z : G.Home) (N : Nat) (a : Fin h) : Nat :=
  cup Access.cost N (z.access G.solved a)

theorem markCapBound (z : G.Home) (N : Nat) (a : Fin h) :
    G.markCap z N a≤N := cup_upper _ _ _

theorem markCap_of_ball (z : G.Home) (N d : Nat) (a : Fin h)
    (H : Ball G.Edge d z.loc (.inl a)) : G.markCap z N a≤d := by
  obtain ⟨p,P,K⟩ := (G.computed_shortest z a d).mp H
  simp [markCap,cup,P]
  omega

theorem markCap_lip (z : G.Home) (N : Nat) {a b : Fin h} {d : Nat}
    (W : Walk G.Edge (.inl a) (.inl b) d) :
    G.markCap z N b≤G.markCap z N a+d := by
  have H := G.markCapBound z N b
  cases A : z.access G.solved a with
  | none =>
    have P : G.markCap z N a=N := by simp [markCap,cup,A]
    rw [P]
    omega
  | some p =>
    have Q := G.markCap_of_ball z N (p.cost+d) b
      ((show Ball G.Edge p.cost z.loc (.inl a) from
        ⟨p.cost,le_rfl,G.toMark_sound p.proof⟩).join ⟨d,le_rfl,W⟩)
    have Eq : G.markCap z N a=min N p.cost := by simp [markCap,cup,A]
    rw [Eq]
    omega

def lineDirect (z : G.Home) (N : Nat) (e : Fin c) (x : Nat) : Nat :=
  match z with
  | .mark _ => N
  | .inside f y _ => if f=e then (x-y)+(y-x) else N

def lineCap (z : G.Home) (N : Nat) (e : Fin c) (x : Nat) : Nat :=
  min N (min (G.markCap z N (G.left e)+x)
             (min (G.markCap z N (G.right e)+(G.len e-x)) (G.lineDirect z N e x)))

def anyCap (z : G.Home) (N : Nat) : G.Vertex → Nat
  | .inl a => G.markCap z N a
  | .inr ⟨e,x⟩ => G.lineCap z N e (x.val+1)

theorem direct_left (z : G.Home) (N : Nat) (e : Fin c) :
    G.markCap z N (G.left e) ≤ G.lineDirect z N e 0 := by
  cases z with
  | mark a => exact G.markCapBound _ _ _
  | inside f y Y =>
    unfold lineDirect
    by_cases H : f=e
    · subst f
      simp only [if_true,Nat.zero_sub,Nat.sub_zero,Nat.zero_add]
      apply G.markCap_of_ball
      rw [← G.site_zero e]
      exact G.siteBall e Y.le (by omega) (by omega) (by omega)
    · simp only [if_neg H]
      exact G.markCapBound _ _ _

theorem direct_right (z : G.Home) (N : Nat) (e : Fin c) :
    G.markCap z N (G.right e) ≤ G.lineDirect z N e (G.len e) := by
  cases z with
  | mark a => exact G.markCapBound _ _ _
  | inside f y Y =>
    unfold lineDirect
    by_cases H : f=e
    · subst f
      simp only [if_true,Nat.sub_eq_zero_of_le Y.le,Nat.add_zero]
      apply G.markCap_of_ball
      rw [← G.site_end e]
      exact G.siteBall e Y.le le_rfl (by omega) (by omega)
    · simp only [if_neg H]
      exact G.markCapBound _ _ _

theorem anyCap_site (z : G.Home) (N : Nat) (e : Fin c) (x : Nat) (X : x≤G.len e) :
    G.anyCap z N (G.site e x)=G.lineCap z N e x := by
  by_cases A : x=0
  · subst x
    have P := G.markCap_lip z N ((show Walk G.Edge (.inl (G.left e)) (.inl (G.right e))
        (G.len e) from by simpa using G.along e 0 (G.len e) (by simp)).reverse G.edgeSymm)
    have Q := G.direct_left z N e
    have R := G.markCapBound z N (G.left e)
    simp only [site_zero,anyCap,lineCap,Nat.add_zero,Nat.sub_zero]
    omega
  by_cases B : x=G.len e
  · subst x
    have P := G.markCap_lip z N (show Walk G.Edge (.inl (G.left e)) (.inl (G.right e))
        (G.len e) from by simpa using G.along e 0 (G.len e) (by simp))
    have Q := G.direct_right z N e
    have R := G.markCapBound z N (G.right e)
    simp only [site_end,anyCap,lineCap,Nat.sub_self,Nat.add_zero]
    omega
  · have H : x<G.len e := by omega
    simp only [site,dif_neg A,dif_pos H,anyCap]
    have Z : x-1+1=x := by omega
    rw [Z]

theorem lineCap_lip (z : G.Home) (N : Nat) (e : Fin c) (x : Nat) :
    G.lineCap z N e x≤G.lineCap z N e (x+1)+1 ∧
    G.lineCap z N e (x+1)≤G.lineCap z N e x+1 := by
  cases z with
  | mark a => simp only [lineCap,lineDirect]; omega
  | inside f y Y =>
    by_cases H : f=e <;> simp [lineCap,lineDirect,H] <;> omega

theorem anyCap_edge (z : G.Home) (N : Nat) {a b : G.Vertex} (E : G.Edge a b) :
    G.anyCap z N b≤G.anyCap z N a+1 := by
  cases E with
  | fwd e x H =>
    rw [G.anyCap_site z N e x (by omega),G.anyCap_site z N e (x+1) (by omega)]
    exact (G.lineCap_lip z N e x).2
  | bwd e x H =>
    rw [G.anyCap_site z N e (x+1) (by omega),G.anyCap_site z N e x (by omega)]
    exact (G.lineCap_lip z N e x).1

theorem anyCap_origin (z : G.Home) (N : Nat) : G.anyCap z N z.loc=0 := by
  cases z with
  | mark a =>
    exact Nat.eq_zero_of_le_zero (G.markCap_of_ball (.mark a) N 0 a (Ball.self _ _ _))
  | inside f y Y =>
    simp only [Home.loc,G.anyCap_site _ _ _ _ Y.le,lineCap,lineDirect,if_true,
      Nat.sub_self,Nat.zero_add,Nat.min_zero]

theorem anyCap_walk (z : G.Home) (N : Nat) {a b : G.Vertex} {n : Nat}
    (W : Walk G.Edge a b n) : G.anyCap z N b≤G.anyCap z N a+n := by
  induction W with
  | nil => simp
  | step E _ ih =>
    have J := G.anyCap_edge z N E
    omega

/-- An arbitrary point's clipped distance is exact below the clipping
    threshold. This covers two interior centers, including the same-corridor
    direct option. -/
theorem point_distance (z y : G.Home) (d : Nat) :
    Ball G.Edge d z.loc y.loc ↔ G.anyCap z (d+1) y.loc≤d := by
  constructor
  · rintro ⟨n,N,W⟩
    have J := G.anyCap_walk z (d+1) W
    rw [G.anyCap_origin] at J
    omega
  · intro H
    cases y with
    | mark a =>
      change G.markCap z (d+1) a≤d at H
      exact (G.computed_shortest z a d).mpr (cup_atMost (N:=d+1) H (by omega))
    | inside e x X =>
      simp only [Home.loc,G.anyCap_site _ _ _ _ X.le,lineCap] at H
      have D :
          G.markCap z (d+1) (G.left e)+x ≤ d ∨
          G.markCap z (d+1) (G.right e)+(G.len e-x)≤d ∨
          G.lineDirect z (d+1) e x≤d := by omega
      rcases D with L|R|U
      · have A : AtMost Access.cost (z.access G.solved (G.left e)) (d-x) :=
          cup_atMost (N:=d+1) (by change G.markCap z (d+1) (G.left e)≤d-x; omega) (by omega)
        obtain ⟨p,P,Q⟩ := A
        have route : Walk G.Edge (.inl (G.left e)) (G.site e x) x := by
          simpa using G.along e 0 x (by simpa using X.le)
        exact ⟨p.cost+x,by omega,(G.toMark_sound p.proof).join route⟩
      · have A : AtMost Access.cost (z.access G.solved (G.right e)) (d-(G.len e-x)) :=
          cup_atMost (N:=d+1)
            (by change G.markCap z (d+1) (G.right e)≤d-(G.len e-x); omega) (by omega)
        obtain ⟨p,P,Q⟩ := A
        have endEq : x+(G.len e-x)=G.len e := by omega
        have route : Walk G.Edge (.inl (G.right e)) (G.site e x) (G.len e-x) := by
          simpa [endEq] using (G.along e x (G.len e-x) (by omega)).reverse G.edgeSymm
        exact ⟨p.cost+(G.len e-x),by omega,(G.toMark_sound p.proof).join route⟩
      · cases z with
        | mark a => simp [lineDirect] at U
        | inside f y Y =>
          by_cases E : f=e
          · subst f
            simp [lineDirect] at U
            exact G.siteBall e Y.le X.le (by omega) (by omega)
          · simp [lineDirect,E] at U

def EndpointReach (z : G.Home) (v : Fin h) (offset d : Nat) : Prop :=
  ∃ entry, z.access G.solved v=some entry ∧ entry.cost+offset≤d

def SameCorridorReach (z : G.Home) (e : Fin c) (x d : Nat) : Prop :=
  match z with
  | .mark _ => False
  | .inside f y _ => f=e ∧ (x-y)+(y-x)≤d

theorem endpointReach_cap (z : G.Home) (v : Fin h) (offset d : Nat) :
    G.EndpointReach z v offset d ↔ G.markCap z (d+1) v+offset≤d := by
  cases E : z.access G.solved v with
  | none => simp [EndpointReach,markCap,cup,E]; omega
  | some p =>
    simp [EndpointReach,markCap,cup,E]
    omega

theorem sameCorridorReach_cap (z : G.Home) (e : Fin c) (x d : Nat) :
    G.SameCorridorReach z e x d ↔ G.lineDirect z (d+1) e x≤d := by
  cases z with
  | mark a => simp [SameCorridorReach,lineDirect]
  | inside f y Y => by_cases E : f=e <;> simp [SameCorridorReach,lineDirect,E]

theorem expanded_three_cases (z : G.Home) (e : Fin c) (x d : Nat)
    (X : x<G.len e) :
    Ball G.Edge d z.loc (G.site e x) ↔
      G.EndpointReach z (G.left e) x d ∨
      G.EndpointReach z (G.right e) (G.len e-x) d ∨
      G.SameCorridorReach z e x d := by
  have H := G.point_distance z (Home.inside e x X) d
  change Ball G.Edge d z.loc (G.site e x) ↔ G.anyCap z (d+1) (G.site e x)≤d at H
  rw [H,G.anyCap_site z (d+1) e x X.le]
  rw [G.endpointReach_cap,G.endpointReach_cap,G.sameCorridorReach_cap]
  unfold lineCap
  omega

#print axioms expanded_three_cases
#print axioms point_distance
end BurningVerified.Corridors
