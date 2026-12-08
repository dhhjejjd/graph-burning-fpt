import PlanarProposer
set_option maxHeartbeats 2100000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem determinant_sign (u v : Z2) (H : |detZ u v|=1) :
    detZ u v=1 ∨ detZ u v= -1 := by
  by_cases T : 0≤detZ u v
  · left
    rwa [abs_of_nonneg T] at H
  · right
    rw [abs_of_neg (lt_of_not_ge T)] at H
    omega

def basisCoords (u v z : Z2) : Z2 :=
  let d := detZ u v
  (d*detZ z v,d*detZ u z)

theorem basis_roundtrip (u v z : Z2) (D : |detZ u v|=1) :
    zcomb u v (basisCoords u v z)=z := by
  have X : detZ u v*detZ u v=1 := by
    rcases determinant_sign u v D with E|E <;> rw [E] <;> decide
  apply Prod.ext
  · calc
      _=detZ u v*detZ u v*z.1 := by unfold zcomb basisCoords detZ; ring
      _=z.1 := by rw [X,one_mul]
  · calc
      _=detZ u v*detZ u v*z.2 := by unfold zcomb basisCoords detZ; ring
      _=z.2 := by rw [X,one_mul]

theorem comb_twice (a b u v z : Z2) :
    zcomb (zcomb a b u) (zcomb a b v) z=zcomb a b (zcomb u v z) := by
  apply Prod.ext <;> (unfold zcomb; ring)

theorem gauss_shortest_original (a b z : Z2) (H : detZ a b≠0) (Z : z≠(0,0)) :
    sqZ (gauss (Frame.initial a b)).p≤sqZ (zcomb a b z) := by
  let s := gauss (Frame.initial a b)
  obtain ⟨⟨P,Q,D⟩,R⟩ := gauss_reduced a b H
  change s.p=zcomb a b s.u at P
  change s.q=zcomb a b s.v at Q
  let t := basisCoords s.u s.v z
  have E : zcomb s.u s.v t=z := basis_roundtrip s.u s.v z D
  have NZ : t.1≠0 ∨ t.2≠0 := by
    by_contra! T
    have K : t=(0,0) := Prod.ext T.1 T.2
    have F : zcomb s.u s.v t=(0,0) := by rw [K]; simp [zcomb]
    exact Z (E.symm.trans F)
  have F := reduced_frame_shortest s R t.1 t.2 NZ
  change sqZ s.p≤sqZ (zcomb s.p s.q t) at F
  rw [P,Q,comb_twice,E] at F
  change sqZ s.p≤_
  rw [P]
  exact F

theorem unimodular_normal_primitive (u v : Z2) (H : |detZ u v|=1) :
    divisor (vectorAt u)=1 := by
  let d := divisor (vectorAt u)
  have P : (d:ℤ)∣u.1 := divisor_dvd_coeff (vectorAt u) (0:Fin 2)
  change (d:ℤ)∣vectorAt u (0:Fin 2) at P
  have Q : (d:ℤ)∣u.2 := divisor_dvd_coeff (vectorAt u) (1:Fin 2)
  have J : (d:ℤ)∣detZ u v :=
    dvd_sub (dvd_mul_of_dvd_left P _) (dvd_mul_of_dvd_left Q _)
  have K : (d:ℤ)∣1 := by
    rcases determinant_sign u v H with E|E
    · rwa [E] at J
    · rw [E] at J
      simpa using dvd_neg.mpr J
  exact Nat.dvd_one.mp (by exact_mod_cast K)

theorem gauss_normal_primitive (a b : Z2) (H : detZ a b≠0) :
    divisor (vectorAt (gauss (Frame.initial a b)).u)=1 :=
  unimodular_normal_primitive _ _ (gauss_reduced a b H).1.2.2

#print axioms gauss_shortest_original
#print axioms gauss_normal_primitive
end BurningVerified.Symbolic.Refute.Planar
