import RunGraphPlan
import CompactOdd

namespace BurningOrdinary.Batch

theorem window_mass (r : Run) (q : ℕ) (H : hit q r) :
    windowHi r q=windowLo r q+odd q := by
  have B : q+1≤r.hi := H.2
  have E := Nat.pow_le_pow_left B 2
  have F : (q+1)^2=q^2+odd q := by unfold odd; ring
  unfold windowHi windowLo aboveMass
  omega

/-- The inverse square root query identifies the actual covering window,
    even when its right edge is clipped by the remaining gap. -/
theorem selected_window (x s n : ℕ) (rs : List Run)
    (N : (expandRuns rs).Nodup) (X : x<n) (C : x<runMass rs) :
    ∃ q∈expandRuns rs, ∃ b w,
      pointRadiusRuns x rs=some q ∧ centerRuns q rs s n=some (b+w/2) ∧
      b≤s+x ∧ s+x<b+w ∧ b+w≤s+n ∧ w≤odd q := by
  induction rs generalizing x s n with
  | nil => simp [runMass] at C
  | cons r rs ih =>
    change (r.expand++expandRuns rs).Nodup at N
    obtain ⟨_,D,F⟩ := List.nodup_append.mp N
    by_cases T : x<squareMass r
    · let q := pointRadius r x
      have ⟨H,A,B⟩ := pointRadius_exact r x T
      change hit q r at H
      change windowLo r q≤x at A
      change x<windowHi r q at B
      have E := window_mass r q H
      let u := advance n (windowLo r q)
      let w := min (n-u) (odd q)
      have J : u=windowLo r q := min_eq_right (by omega)
      have U : n-u≤n := Nat.sub_le .. 
      have W : u≤x ∧ x<u+w ∧ u+w≤n ∧ w≤odd q := by
        change u≤x ∧ x<u+min (n-u) (odd q) ∧ u+min (n-u) (odd q)≤n ∧ min (n-u) (odd q)≤odd q
        omega
      refine ⟨q,List.mem_append_left _ ((expand_mem ..).mpr H),s+u,w,?_,?_,by omega,
        by omega,by omega,W.2.2.2⟩
      · simp [pointRadiusRuns,T,q]
      · have P : centerRun q r s n=some (s+u+w/2) := by
          simp [centerRun,H,aboveMass,windowLo,w,u]
        simp [centerRuns,P]
    · change x<squareMass r+runMass rs at C
      let u := squareMass r
      have U : u≤n := by omega
      have Y : x-u<n-u := by omega
      have Z : x-u<runMass rs := by omega
      obtain ⟨q,Q,b,w,P,E,A,B,S,W⟩ := ih (x-u) (s+u) (n-u) D Y Z
      have Miss : ¬hit q r := fun H => F _ ((expand_mem ..).mpr H) _ Q rfl
      refine ⟨q,List.mem_append_right _ Q,b,w,?_,?_,by omega,by omega,by omega,W⟩
      · simp [pointRadiusRuns,T,u,P]
      · simp only [centerRuns,centerRun,if_neg Miss]
        change centerRuns q rs (s+advance n u) (n-advance n u)=_
        rw [show advance n u=u from min_eq_right U,E]

#print axioms selected_window
end BurningOrdinary.Batch

namespace BurningVerified.Corridors
open BurningOrdinary BurningOrdinary.Batch
variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

theorem inverse_window_ball (e : Fin c) (rs : List Run) (s n x : ℕ)
    (B : s+n≤G.len e) (N : (expandRuns rs).Nodup) (X : x<n) (C : n≤runMass rs) :
    ∃ q∈expandRuns rs, ∃ y, pointRadiusRuns x rs=some q ∧ centerRuns q rs s n=some y ∧
      Ball G.Edge q (G.site e y) (G.site e (s+x)) := by
  obtain ⟨q,Q,a,w,I,J,K,L,M,P⟩ := selected_window x s n rs N X (X.trans_le C)
  exact ⟨q,Q,a+w/2,I,J,G.tileBall e a w q (s+x) (M.trans B) P K L⟩

#print axioms inverse_window_ball

/-- The reverse query names a radius from the actual graph plan, not merely
    a covering ball from an independently realizable tiling. -/
theorem uncovered_radius_query {m : ℕ} (default : G.Vertex)
    {ss : List G.Source} {R : Fin c → List Run}
    (A : ∀ e q,q∈expandRuns (R e) → q<m)
    (H : G.ListAssignment ss (fun e => boundedFin m (expandRuns (R e))))
    (e : Fin c) (j : ℕ) (U : G.uncovered ss e j) :
    ∃ q<m,
      pointRadiusRuns (j-G.gapStart m ss [] e) (R e)=some q ∧
      Ball G.Edge q (G.runAssignedCenter m default ss R q) (G.site e j) := by
  let a := G.gapStart m ss [] e
  let n := G.gapLength m ss [] e
  have ⟨L,RJ⟩ := (G.uncovered_exact m H.ready H.contact [] e j).mp U
  change a≤j at L
  change j<a+n at RJ
  have Pos : 0<n := by omega
  have End : a+n≤G.len e := by
    dsimp [a,n,gapStart,gapLength] at *
    omega
  have V := boundedFin_values m (expandRuns (R e)) (A e)
  have ND : (expandRuns (R e)).Nodup := by
    rw [← V]
    exact (H.distinct e).map Fin.val_injective
  have En : n≤runMass (R e) := by
    rw [← runMass_expand,← V]
    change n≤(((boundedFin m (expandRuns (R e))).map Fin.val).map odd).sum
    rw [List.map_map]
    exact H.enough e
  obtain ⟨q,Q,y,I,J,B⟩ := G.inverse_window_ball e (R e) a n (j-a) End ND (by omega) En
  let i : Fin m := ⟨q,A e q Q⟩
  have Mem : i∈boundedFin m (expandRuns (R e)) := by
    rw [← V] at Q
    obtain ⟨k,K,E⟩ := List.mem_map.mp Q
    have W : k=i := Fin.ext E
    rwa [W] at K
  have C := centerList_eq i (boundedFin m (expandRuns (R e))) a n
  rw [V,← centerRuns_exact] at C
  have F : packedCenter i (boundedFin m (expandRuns (R e))) a n=some y := by
    exact C.symm.trans J
  have GC := G.assignedCenter_ordinary default H Mem F
  have GQ : G.runAssignedCenter m default ss R q=G.site e y :=
    (G.runAssignedCenter_exact m default ss R A q).trans GC
  refine ⟨q,i.isLt,I,?_⟩
  rw [GQ]
  rwa [show a+(j-a)=j by omega] at B

#print axioms uncovered_radius_query
end BurningVerified.Corridors
