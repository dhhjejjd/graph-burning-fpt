import SpatialDual
set_option maxHeartbeats 3600000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

/-- The determinant takes vectors as columns. -/
def volume (a b c : Q3) : ℚ := dotQ c (cross a b)

theorem volume_cyc (a b c : Q3) : volume a b c=volume b c a := by
  unfold volume dotQ cross
  ring

structure Tet where
  p₀ : Q3
  p₁ : Q3
  p₂ : Q3
  p₃ : Q3

def Tet.first (T : Tet) : Q3 := subQ T.p₁ T.p₀
def Tet.second (T : Tet) : Q3 := subQ T.p₂ T.p₀
def Tet.third (T : Tet) : Q3 := subQ T.p₃ T.p₀
def Tet.det (T : Tet) : ℚ := volume T.first T.second T.third
def Tet.score (T : Tet) : ℚ := |T.det|

def zeroTet : Tet := ⟨(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩

def tetrahedra (ps : List Q3) : List Tet :=
  let qs := ps.eraseDups
  qs.flatMap fun a=>qs.flatMap fun b=>qs.flatMap fun c=>qs.map fun d=>⟨a,b,c,d⟩

def chooseTet (a b : Tet) : Tet := if a.score<b.score then b else a

theorem chooseTet_members (a b : Tet) : chooseTet a b=a ∨ chooseTet a b=b := by
  unfold chooseTet
  split <;> simp

theorem chooseTet_bounds (a b : Tet) :
    a.score≤(chooseTet a b).score ∧ b.score≤(chooseTet a b).score := by
  unfold chooseTet
  split
  · rename_i H
    exact ⟨H.le,le_rfl⟩
  · rename_i H
    exact ⟨le_rfl,le_of_not_gt H⟩

theorem foldTet_spec (ts : List Tet) (b : Tet) :
    let G := ts.foldl chooseTet b
    G∈b::ts ∧ ∀ T∈b::ts,T.score≤G.score := by
  induction ts generalizing b with
  | nil => simp
  | cons a ts ih =>
    let c := chooseTet b a
    obtain ⟨C,Q⟩ := ih c
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp C with X|X
      · rcases chooseTet_members b a with W|W
        · exact List.mem_cons.mpr (Or.inl (X.trans W))
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (X.trans W)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ X)
    · intro T V
      rcases List.mem_cons.mp V with rfl|V
      · exact (chooseTet_bounds T a).1.trans (Q c (by simp))
      · rcases List.mem_cons.mp V with rfl|V
        · exact (chooseTet_bounds b T).2.trans (Q c (by simp))
        · exact Q _ (List.mem_cons_of_mem _ V)

def bestTet (ps : List Q3) : Tet := (tetrahedra ps).foldl chooseTet zeroTet

theorem tet_in (ps : List Q3) (a b c d : Q3) (A : a∈ps) (B : b∈ps) (C : c∈ps) (D : d∈ps) :
    (⟨a,b,c,d⟩ : Tet)∈tetrahedra ps :=
  List.mem_flatMap.mpr ⟨a,List.mem_eraseDups.mpr A,
    List.mem_flatMap.mpr ⟨b,List.mem_eraseDups.mpr B,List.mem_flatMap.mpr
    ⟨c,List.mem_eraseDups.mpr C,List.mem_map.mpr ⟨d,List.mem_eraseDups.mpr D,rfl⟩⟩⟩⟩

theorem bestTet_max (ps : List Q3) (a b c d : Q3) (A : a∈ps) (B : b∈ps) (C : c∈ps) (D : d∈ps) :
    (⟨a,b,c,d⟩ : Tet).score≤(bestTet ps).score :=
  (foldTet_spec (tetrahedra ps) zeroTet).2 _ (List.mem_cons_of_mem _ (tet_in ps a b c d A B C D))

theorem bestTet_vertices (ps : List Q3) (H : 0<(bestTet ps).score) :
    (bestTet ps).p₀∈ps ∧ (bestTet ps).p₁∈ps ∧ (bestTet ps).p₂∈ps ∧ (bestTet ps).p₃∈ps := by
  rcases List.mem_cons.mp (foldTet_spec (tetrahedra ps) zeroTet).1 with E|T
  · have E' : bestTet ps=zeroTet := E
    rw [E'] at H
    have Z : zeroTet.score=0 := by norm_num [zeroTet,Tet.score,Tet.det,Tet.first,Tet.second,Tet.third,volume,dotQ,cross,subQ]
    simp [Z] at H
  · obtain ⟨p,P,A⟩ := List.mem_flatMap.mp T
    obtain ⟨q,Q,B⟩ := List.mem_flatMap.mp A
    obtain ⟨r,R,C⟩ := List.mem_flatMap.mp B
    obtain ⟨s,S,G⟩ := List.mem_map.mp C
    change (⟨p,q,r,s⟩ : Tet)=bestTet ps at G
    rw [← G]
    exact ⟨List.mem_eraseDups.mp P,List.mem_eraseDups.mp Q,
      List.mem_eraseDups.mp R,List.mem_eraseDups.mp S⟩

/-- Rational evaluation of the three chart coordinates. -/
def tetCoords (T : Tet) (x : Q3) : Q3 :=
  let y := subQ x T.p₀
  (dotQ (cross T.second T.third) y/T.det,
   dotQ (cross T.third T.first) y/T.det,
   dotQ (cross T.first T.second) y/T.det)

theorem neg_dot_left (a p : Q3) : dotQ (negateQ a) p= -dotQ a p := by
  rw [dot_comm, dot_negate, dot_comm p]

theorem shifted_bound (rs : List QRow) (B : QBound rs) (a p o : Q3) (P : Feas rs p) (K : ℚ)
    (H : ∀ v∈vertices rs,|dotQ a (subQ v o)|≤K) :
    |dotQ a (subQ p o)|≤K := by
  obtain ⟨u,U,J⟩ := vertex_dominates rs B p a P
  obtain ⟨v,V,T⟩ := vertex_dominates rs B p (negateQ a) P
  rw [neg_dot_left,neg_dot_left] at T
  have X := (abs_le.mp (H u U)).2
  have Y := (abs_le.mp (H v V)).1
  rw [dot_sub] at X Y
  rw [dot_sub,abs_le]
  exact ⟨by linarith only [Y,T],by linarith only [X,J]⟩

theorem bestTet_encloses (rs : List QRow) (B : QBound rs) (x : Q3) (P : Feas rs x)
    (H : 0<(bestTet (vertices rs)).score) :
    let z := tetCoords (bestTet (vertices rs)) x
    |z.1|≤1 ∧ |z.2.1|≤1 ∧ |z.2.2|≤1 := by
  let ps := vertices rs
  let T := bestTet ps
  obtain ⟨A,B',C,D⟩ := bestTet_vertices ps H
  have X (y : Q3) (Y : y∈ps) : |dotQ (cross T.second T.third) (subQ y T.p₀)|≤|T.det| := by
    have R := bestTet_max ps T.p₀ y T.p₂ T.p₃ A Y C D
    change |volume (subQ y T.p₀) T.second T.third|≤|T.det| at R
    rw [volume_cyc] at R
    rw [dot_comm (cross T.second T.third)]
    exact R
  have Y (y : Q3) (Y : y∈ps) : |dotQ (cross T.third T.first) (subQ y T.p₀)|≤|T.det| := by
    have R := bestTet_max ps T.p₀ T.p₁ y T.p₃ A B' Y D
    change |volume T.first (subQ y T.p₀) T.third|≤|T.det| at R
    rw [volume_cyc,volume_cyc] at R
    rw [dot_comm (cross T.third T.first)]
    exact R
  have Z (y : Q3) (Y : y∈ps) : |dotQ (cross T.first T.second) (subQ y T.p₀)|≤|T.det| := by
    have R := bestTet_max ps T.p₀ T.p₁ T.p₂ y A B' C Y
    change |volume T.first T.second (subQ y T.p₀)|≤|T.det| at R
    rw [dot_comm (cross T.first T.second)]
    exact R
  have Ha : 0 < |T.det| := H
  have divB (v : ℚ) (V : |v|≤|T.det|) : |v/T.det|≤1 := by
    apply (mul_le_mul_iff_of_pos_right Ha).mp
    rw [← abs_mul,div_mul_cancel₀ _ (abs_pos.mp Ha),one_mul]
    exact V
  exact ⟨divB _ (shifted_bound rs B _ x T.p₀ P _ X),divB _ (shifted_bound rs B _ x T.p₀ P _ Y),
    divB _ (shifted_bound rs B _ x T.p₀ P _ Z)⟩

def transposeT (T : Tet) (d : Q3) : Q3 :=
  (dotQ d T.first,dotQ d T.second,dotQ d T.third)

theorem tet_objective (T : Tet) (x d : Q3) (D : T.det≠0) :
    dotQ d x=dotQ d T.p₀+dotQ (transposeT T d) (tetCoords T x) := by
  let a := T.first
  let b := T.second
  let c := T.third
  let y := subQ x T.p₀
  have J : dotQ d y*T.det=
      dotQ d a*dotQ (cross b c) y+dotQ d b*dotQ (cross c a) y+dotQ d c*dotQ (cross a b) y := by
    change dotQ d y*volume a b c=_
    unfold volume dotQ cross
    ring
  have R := (eq_div_iff D).mpr J
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc] at R
  change dotQ d y=dotQ (transposeT T d) (tetCoords T x) at R
  have S := dot_sub d x T.p₀
  change dotQ d y=dotQ d x-dotQ d T.p₀ at S
  linarith only [R,S]

theorem dot_unit_box (a z : Q3) (X : |z.1|≤1) (Y : |z.2.1|≤1) (Z : |z.2.2|≤1) :
    |dotQ a z|≤|a.1|+|a.2.1|+|a.2.2| := by
  unfold dotQ
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) X
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) Y
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) Z

#print axioms bestTet_encloses
end BurningVerified.Symbolic.Refute.Spatial
