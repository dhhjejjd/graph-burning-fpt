import PlanarVertices
import PlanarGeometry
set_option maxHeartbeats 2900000
namespace BurningVerified.Symbolic.Refute.Planar

theorem chooseTri_bounds (a b : Tri) :
    a.resolving≤(chooseTri a b).resolving ∧ b.resolving≤(chooseTri a b).resolving := by
  unfold chooseTri
  split
  · exact ⟨le_of_lt (by assumption),le_rfl⟩
  · exact ⟨le_rfl,le_of_not_gt (by assumption)⟩

theorem foldTri_spec (xs : List Tri) (b : Tri) :
    let M := xs.foldl chooseTri b
    M∈b::xs ∧ ∀ t∈b::xs,t.resolving≤M.resolving := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    let c := chooseTri b a
    obtain ⟨C,U⟩ := ih c
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp C with H|H
      · have E : c=a ∨ c=b := by
          unfold c chooseTri
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
        change List.foldl chooseTri c xs∈b::a::xs
        rcases E with E|E
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (H.trans E)))
        · exact List.mem_cons.mpr (Or.inl (H.trans E))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ H)
    · intro t T
      rcases List.mem_cons.mp T with rfl|T
      · exact (chooseTri_bounds t a).1.trans (U c (by simp))
      · rcases List.mem_cons.mp T with rfl|T
        · exact (chooseTri_bounds b t).2.trans (U c (by simp))
        · exact U _ (List.mem_cons_of_mem _ T)

theorem mkTri_mem (ps : List Q2) (p q r : Q2) (P : p∈ps) (Q : q∈ps) (R : r∈ps) :
    mkTri p q r∈triangles ps :=
  List.mem_flatMap.mpr ⟨p,P,List.mem_flatMap.mpr ⟨q,Q,List.mem_map.mpr ⟨r,R,rfl⟩⟩⟩

theorem maxTriangle_bounds (ps : List Q2) (p q r : Q2) (P : p∈ps) (Q : q∈ps) (R : r∈ps) :
    |detQ (subQ q p) (subQ r p)|≤(maxTriangle ps).resolving :=
  (foldTri_spec (triangles ps) emptyTri).2 _ (List.mem_cons_of_mem _ (mkTri_mem ps p q r P Q R))

theorem maxTriangle_valid (ps : List Q2) (H : 0<(maxTriangle ps).resolving) :
    (maxTriangle ps).first∈ps ∧ (maxTriangle ps).second∈ps ∧
      (maxTriangle ps).third∈ps ∧
      (maxTriangle ps).resolving=
        |detQ (subQ (maxTriangle ps).second (maxTriangle ps).first)
          (subQ (maxTriangle ps).third (maxTriangle ps).first)| := by
  have T := (foldTri_spec (triangles ps) emptyTri).1
  change maxTriangle ps∈emptyTri::triangles ps at T
  rcases List.mem_cons.mp T with E|T
  · simp [E,emptyTri] at H
  · unfold triangles at T
    obtain ⟨p,P,R⟩ := List.mem_flatMap.mp T
    obtain ⟨q,Q,R'⟩ := List.mem_flatMap.mp R
    obtain ⟨r,T',L⟩ := List.mem_map.mp R'
    rw [← L]
    exact ⟨P,Q,T',rfl⟩

theorem shifted_objective_bound (rows : List QRow) (B : QBound rows)
    (o c x : Q2) (P : Feas rows x) (M : ℚ)
    (H : ∀ p∈vertices rows,|dotQ c (subQ p o)|≤M) :
    |dotQ c (subQ x o)|≤M := by
  have E (p : Q2) : dotQ c (subQ p o)=dotQ c p-dotQ c o := by
    unfold dotQ subQ; ring
  obtain ⟨p,V,J⟩ := vertex_dominates rows B x c P
  obtain ⟨q,Q,K⟩ := vertex_dominates rows B x (negateQ c) P
  have N (z : Q2) : dotQ (negateQ c) z= -dotQ c z := by unfold dotQ negateQ; ring
  rw [N,N] at K
  have U := (abs_le.mp (H p V)).2
  have L := (abs_le.mp (H q Q)).1
  rw [E] at U L
  rw [E,abs_le]
  exact ⟨by linarith,by linarith⟩

def triVector1 (T : Tri) : Q2 := subQ T.second T.first
def triVector2 (T : Tri) : Q2 := subQ T.third T.first
def triDet (T : Tri) : ℚ := detQ (triVector1 T) (triVector2 T)
def coordinates (T : Tri) (x : Q2) : Q2 :=
  let y := subQ x T.first
  (detQ y (triVector2 T)/triDet T,detQ (triVector1 T) y/triDet T)

theorem triangle_enclosure (rows : List QRow) (B : QBound rows) (x : Q2) (X : Feas rows x)
    (H : 0<(maxTriangle (vertices rows)).resolving) :
    |(coordinates (maxTriangle (vertices rows)) x).1|≤1 ∧
      |(coordinates (maxTriangle (vertices rows)) x).2|≤1 := by
  let T := maxTriangle (vertices rows)
  let a := triVector1 T
  let b := triVector2 T
  obtain ⟨P,Q,R,E⟩ := maxTriangle_valid (vertices rows) H
  have H' : 0 < |triDet T| := E ▸ H
  have A : ∀ p∈vertices rows,|detQ (subQ p T.first) b|≤|triDet T| := by
    intro p P'
    have M := maxTriangle_bounds (vertices rows) T.first p T.third P P' R
    exact M.trans_eq E
  have C : ∀ p∈vertices rows,|detQ a (subQ p T.first)|≤|triDet T| := by
    intro p P'
    have M := maxTriangle_bounds (vertices rows) T.first T.second p P Q P'
    exact M.trans_eq E
  have Ea (y : Q2) : dotQ (b.2,-b.1) y=detQ y b := by unfold dotQ detQ; ring
  have Eb (y : Q2) : dotQ (-a.2,a.1) y=detQ a y := by unfold dotQ detQ; ring
  have G := shifted_objective_bound rows B T.first (b.2,-b.1) x X _ (by simpa only [Ea] using A)
  have K := shifted_objective_bound rows B T.first (-a.2,a.1) x X _ (by simpa only [Eb] using C)
  rw [Ea] at G
  rw [Eb] at K
  change |detQ (subQ x T.first) b/triDet T|≤1 ∧ |detQ a (subQ x T.first)/triDet T|≤1
  have small (v : ℚ) (V : |v|≤|triDet T|) : |v/triDet T|≤1 := by
    have D : triDet T≠0 := abs_pos.mp H'
    apply (mul_le_mul_iff_of_pos_right H').mp
    rw [← abs_mul,div_mul_cancel₀ _ D,one_mul]
    exact V
  exact ⟨small _ G,small _ K⟩

def triPoint (T : Tri) (s t : ℚ) : Q2 :=
  moveQ (moveQ T.first (triVector1 T) s) (triVector2 T) t

theorem triangle_contains (rows : List QRow) (T : Tri) (s t : ℚ)
    (P : Feas rows T.first) (Q : Feas rows T.second) (R : Feas rows T.third)
    (S : 0≤s) (U : 0≤t) (W : s+t≤1) : Feas rows (triPoint T s t) := by
  intro r M
  have A := mul_le_mul_of_nonneg_left (P r M) (show 0≤1-s-t by linarith)
  have B := mul_le_mul_of_nonneg_left (Q r M) S
  have C := mul_le_mul_of_nonneg_left (R r M) U
  have E (x y : Q2) : rowValue r (subQ x y)=rowValue r x-rowValue r y := by
    unfold rowValue dotQ subQ; ring
  unfold triPoint triVector1 triVector2
  rw [row_move,row_move,E,E]
  nlinarith only [A,B,C]

theorem coordinates_roundtrip (T : Tri) (x : Q2) (D : triDet T≠0) :
    triPoint T (coordinates T x).1 (coordinates T x).2=x := by
  let a := triVector1 T
  let b := triVector2 T
  let y := subQ x T.first
  have H1 : detQ y b*a.1+detQ a y*b.1=(triDet T)*y.1 := by
    change detQ y b*a.1+detQ a y*b.1=detQ a b*y.1
    unfold detQ; ring
  have H2 : detQ y b*a.2+detQ a y*b.2=(triDet T)*y.2 := by
    change detQ y b*a.2+detQ a y*b.2=detQ a b*y.2
    unfold detQ; ring
  apply Prod.ext
  · change T.first.1+detQ y b/triDet T*a.1+detQ a y/triDet T*b.1=x.1
    let e := triDet T
    have M := congrArg (fun v : ℚ=>v/e) H1
    change (_+_)/e=(e*y.1)/e at M
    rw [add_div,_root_.mul_div_cancel_left₀ _ D] at M
    rw [show detQ y b/triDet T*a.1=(detQ y b*a.1)/e by rw [div_mul_eq_mul_div],
      show detQ a y/triDet T*b.1=(detQ a y*b.1)/e by rw [div_mul_eq_mul_div],add_assoc,M]
    change T.first.1+(x.1-T.first.1)=x.1
    ring
  · change T.first.2+detQ y b/triDet T*a.2+detQ a y/triDet T*b.2=x.2
    let e := triDet T
    have M := congrArg (fun v : ℚ=>v/e) H2
    change (_+_)/e=(e*y.2)/e at M
    rw [add_div,_root_.mul_div_cancel_left₀ _ D] at M
    rw [show detQ y b/triDet T*a.2=(detQ y b*a.2)/e by rw [div_mul_eq_mul_div],
      show detQ a y/triDet T*b.2=(detQ a y*b.2)/e by rw [div_mul_eq_mul_div],add_assoc,M]
    change T.first.2+(x.2-T.first.2)=x.2
    ring

#print axioms triangle_enclosure
#print axioms triangle_contains
#print axioms coordinates_roundtrip
end BurningVerified.Symbolic.Refute.Planar
