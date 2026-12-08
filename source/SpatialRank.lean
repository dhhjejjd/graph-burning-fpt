import ElementarySpatial
set_option maxHeartbeats 2200000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def anchored (ps : List Q3) : List Q3 :=
  match ps with
  | [] => []
  | p::qs => (p::qs).map (fun q=>subQ q p)

theorem zeroTet_gives_normal (ps : List Q3) (Z : (bestTet ps).score=0) :
    ∃ x,findFrame (anchored ps)=.inl x := by
  cases E : findFrame (anchored ps) with
  | inl a => exact ⟨a,rfl⟩
  | inr f =>
    have J := findFrame_exact (anchored ps)
    simp only [E] at J
    have K : False := by
      cases P : ps with
      | nil => simpa [P,anchored] using J.1
      | cons p qs =>
        let V := p::qs
        have R (a : Q3) (A : a∈anchored ps) : ∃ q∈ps,subQ q p=a := by
          rw [P] at A ⊢
          exact List.mem_map.mp A
        obtain ⟨a,A,X⟩ := R f.a J.1
        obtain ⟨b,B,Y⟩ := R f.b J.2.1
        obtain ⟨c,C,W⟩ := R f.c J.2.2.1
        have T := bestTet_max ps p a b c (by simp [P]) A B C
        have G : |f.det|≤0 := by
          change |volume (subQ a p) (subQ b p) (subQ c p)|≤_ at T
          rw [X,Y,W,Z] at T
          exact T
        exact J.2.2.2 (abs_nonpos_iff.mp G)
    exact K.elim

def affineDirection (base : List Row) : Option (Fin 3→ℤ) :=
  match findFrame (anchored (vertices (base.map rowData))) with
  | .inl q => some (primitiveNormal (clear q))
  | .inr _ => none

theorem affineDirection_sound (base : List Row) (a : Fin 3→ℤ)
    (H : affineDirection base=some a) :
    divisor a=1 ∧ spatialWidth (vertices (base.map rowData)) (castQ a)=0 := by
  let ps := vertices (base.map rowData)
  unfold affineDirection at H
  cases E : findFrame (anchored ps) with
  | inr f => simp [ps,E] at H
  | inl q =>
    have V := findFrame_exact (anchored ps)
    simp only [E] at V
    have J : primitiveNormal (clear q)=a := by simpa only [show vertices (base.map rowData)=ps from rfl,E] using (Option.some.inj
      (show some (primitiveNormal (clear q))=some a by
        simpa only [show vertices (base.map rowData)=ps from rfl,E] using H))
    rw [← J]
    have Prim := primitiveNormal_primitive _ (clear_nz q V.1)
    refine ⟨Prim,?_⟩
    cases X : ps with
    | nil => simp [ps,X,spatialWidth,Planar.spread]
    | cons p qs =>
      have Const (x : Q3) (Y : x∈ps) : dotQ (castQ (primitiveNormal (clear q))) x=
            dotQ (castQ (primitiveNormal (clear q))) p := by
        have W : subQ x p∈anchored ps := by
          rw [X] at Y ⊢
          exact List.mem_map.mpr ⟨x,Y,rfl⟩
        have A := V.2 _ W
        have B : dotQ (subQ x p) (castQ (clear q))=0 := by
          rw [dot_comm (subQ x p),clear_dot,dot_comm q,A,mul_zero]
        rw [divide_dot] at B
        have G : (divisor (clear q):ℚ)≠0 := by
          exact_mod_cast (divisor_pos_of_nonzero _ (clear_nz q V.1)).ne'
        have F := (mul_eq_zero.mp B).resolve_left G
        rw [dot_comm (subQ x p),dot_sub] at F
        exact sub_eq_zero.mp F
      have NN : ps≠[] := by rw [X]; simp
      obtain ⟨j,J',k,K,S⟩ := spatialWidth_attained ps (castQ (primitiveNormal (clear q))) NN
      change spatialWidth ps (castQ (primitiveNormal (clear q)))=0
      rw [S,Const _ J',Const _ K,sub_self]

theorem affineDirection_total (base : List Row)
    (Z : (bestTet (vertices (base.map rowData))).score=0) :
    ∃ a,affineDirection base=some a := by
  obtain ⟨q,Q⟩ := zeroTet_gives_normal _ Z
  exact ⟨primitiveNormal (clear q),by simp [affineDirection,Q]⟩

#print axioms affineDirection_total
#print axioms affineDirection_sound
end BurningVerified.Symbolic.Refute.Spatial
