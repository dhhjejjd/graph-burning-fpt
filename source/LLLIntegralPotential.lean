import LLLPotential3
import DualIntegral
set_option maxHeartbeats 4900000
namespace BurningVerified.Symbolic.Refute.Spatial
open ReducedScan

def scaleVec (d : ℚ) (a : Q3) : Q3 := (d*a.1,d*a.2.1,d*a.2.2)
def zscaleVec (d : ℤ) (a : Z3) : Z3 := (d*a.1,d*a.2.1,d*a.2.2)

def dotInt3 (a b : Z3) : ℤ := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def sqInt3 (a : Z3) : ℤ := a.1^2+a.2.1^2+a.2.2^2
def crossInt3 (a b : Z3) : Z3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

theorem dotInt3_cast (a b : Z3) : (dotInt3 a b:ℚ)=dotQ (rat3 a) (rat3 b) := by
  unfold dotInt3 dotQ rat3
  push_cast
  rfl

theorem sqInt3_cast (a : Z3) : (sqInt3 a:ℚ)=sqQ3 (rat3 a) := by
  unfold sqInt3 sqQ3 rat3
  push_cast
  rfl

theorem crossInt3_cast (a b : Z3) : rat3 (crossInt3 a b)=cross (rat3 a) (rat3 b) := by
  apply extQ <;> simp [rat3,crossInt3,cross]

theorem scaleZ_cast (d : ℤ) (a : Z3) : rat3 (zscaleVec d a)=scaleVec (d:ℚ) (rat3 a) := by
  apply extQ <;> simp [rat3,zscaleVec,scaleVec]

theorem scaleVec_mul (k l : ℚ) (v : Q3) : scaleVec k (scaleVec l v)=scaleVec (k*l) v := by
  apply extQ <;> unfold scaleVec <;> ring

theorem clear_rat3 (v : Q3) : rat3 (triple3 (clear v))=scaleVec (denom v:ℚ) v :=
  let H := clear_coords v
  extQ H.1 H.2.1 H.2.2

theorem sq_scale (k : ℚ) (v : Q3) : sqQ3 (scaleVec k v)=k^2*sqQ3 v := by
  unfold sqQ3 scaleVec
  ring

theorem dot_scale_left (k : ℚ) (a b : Q3) : dotQ (scaleVec k a) b=k*dotQ a b := by
  unfold dotQ scaleVec
  ring

theorem cross_scale (k : ℚ) (a b : Q3) :
    cross (scaleVec k a) (scaleVec k b)=scaleVec (k^2) (cross a b) := by
  apply extQ <;> unfold scaleVec cross <;> ring

def tetDen (T : Tet) : ℕ := denom T.first*denom T.second*denom T.third
theorem tetDen_pos (T : Tet) : 0<tetDen T :=
  Nat.mul_pos (Nat.mul_pos (denom_pos _) (denom_pos _)) (denom_pos _)

def intRow₁ (T : Tet) : Z3 :=
  zscaleVec (denom T.second*denom T.third:ℤ) (triple3 (clear T.first))
def intRow₂ (T : Tet) : Z3 :=
  zscaleVec (denom T.first*denom T.third:ℤ) (triple3 (clear T.second))
def intRow₃ (T : Tet) : Z3 :=
  zscaleVec (denom T.first*denom T.second:ℤ) (triple3 (clear T.third))

theorem intRow₁_cast (T : Tet) : rat3 (intRow₁ T)=scaleVec (tetDen T:ℚ) T.first := by
  rw [intRow₁,scaleZ_cast,clear_rat3,scaleVec_mul]
  push_cast
  unfold tetDen
  push_cast
  congr 1
  ring

theorem intRow₂_cast (T : Tet) : rat3 (intRow₂ T)=scaleVec (tetDen T:ℚ) T.second := by
  rw [intRow₂,scaleZ_cast,clear_rat3,scaleVec_mul]
  push_cast
  unfold tetDen
  push_cast
  congr 1
  ring

theorem intRow₃_cast (T : Tet) : rat3 (intRow₃ T)=scaleVec (tetDen T:ℚ) T.third := by
  rw [intRow₃,scaleZ_cast,clear_rat3,scaleVec_mul]
  push_cast
  unfold tetDen
  push_cast
  congr 1

def actualCol (T : Tet) (u : Z3) : Z3 :=
  (dotInt3 (intRow₁ T) u,dotInt3 (intRow₂ T) u,dotInt3 (intRow₃ T) u)

theorem actualCol_cast (T : Tet) (u : Z3) :
    rat3 (actualCol T u)=scaleVec (tetDen T:ℚ) (transposeT T (rat3 u)) := by
  apply extQ
  · change (dotInt3 (intRow₁ T) u:ℚ)= (tetDen T:ℚ)*dotQ (rat3 u) T.first
    rw [dotInt3_cast,intRow₁_cast,dot_scale_left,dot_comm T.first]
  · change (dotInt3 (intRow₂ T) u:ℚ)= (tetDen T:ℚ)*dotQ (rat3 u) T.second
    rw [dotInt3_cast,intRow₂_cast,dot_scale_left,dot_comm T.second]
  · change (dotInt3 (intRow₃ T) u:ℚ)= (tetDen T:ℚ)*dotQ (rat3 u) T.third
    rw [dotInt3_cast,intRow₃_cast,dot_scale_left,dot_comm T.third]

def potentialInt (T : Tet) (U : Basis3) : ℤ :=
  sqInt3 (actualCol T U.u)*sqInt3 (crossInt3 (actualCol T U.u) (actualCol T U.v))

def potentialNat (T : Tet) (U : Basis3) : ℕ := (potentialInt T U).toNat

theorem potentialInt_cast (T : Tet) (U : Basis3) :
    (potentialInt T U:ℚ)=(tetDen T:ℚ)^6*prefixPotential (col₁ T U) (col₂ T U) := by
  unfold potentialInt col₁ col₂ prefixPotential
  rw [Int.cast_mul,sqInt3_cast,sqInt3_cast,crossInt3_cast,actualCol_cast,actualCol_cast,
    cross_scale,sq_scale,sq_scale]
  ring

theorem potentialNat_cast (T : Tet) (U : Basis3) :
    (potentialNat T U:ℚ)=(tetDen T:ℚ)^6*prefixPotential (col₁ T U) (col₂ T U) := by
  have N (z : Z3) : 0≤sqInt3 z := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have I : 0≤potentialInt T U := mul_nonneg (N _) (N _)
  have E : ((potentialNat T U:ℕ):ℤ)=potentialInt T U := Int.toNat_of_nonneg I
  rw [← potentialInt_cast]
  exact_mod_cast E

theorem potentialNat_pos (T : Tet) (U : Basis3) (D : T.det≠0) (V : U.Unimodular) :
    0<potentialNat T U := by
  have A : (0:ℚ)<(tetDen T:ℚ)^6 := pow_pos (by exact_mod_cast tetDen_pos T) _
  have B := potential_pos (col₁ T U) (col₂ T U) (col₃ T U) (cols_volume_ne T U D V)
  have R : (0:ℚ)<potentialNat T U := (potentialNat_cast T U).symm ▸ mul_pos A B
  exact_mod_cast R

theorem integerPotential_same (T : Tet) (U V : Basis3)
    (H : prefixPotential (col₁ T V) (col₂ T V)=prefixPotential (col₁ T U) (col₂ T U)) :
    potentialNat T V=potentialNat T U := by
  have E : (potentialNat T V:ℚ)=(potentialNat T U:ℚ) := by rw [potentialNat_cast,potentialNat_cast,H]
  exact_mod_cast E

theorem integerPotential_decreases (T : Tet) (U V : Basis3)
    (H : prefixPotential (col₁ T V) (col₂ T V)<3/4*prefixPotential (col₁ T U) (col₂ T U)) :
    4*potentialNat T V<3*potentialNat T U := by
  have A : (0:ℚ)<(tetDen T:ℚ)^6 := pow_pos (by exact_mod_cast tetDen_pos T) _
  have B := mul_lt_mul_of_pos_left H A
  have C : 4*(potentialNat T V:ℚ)<3*(potentialNat T U:ℚ) := by
    rw [potentialNat_cast,potentialNat_cast]
    linarith only [B]
  exact_mod_cast C

#print axioms potentialNat_pos
#print axioms integerPotential_decreases
end BurningVerified.Symbolic.Refute.Spatial
