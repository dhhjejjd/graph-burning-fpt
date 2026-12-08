import SpatialVertices
import SpatialFlatness
import PlanarMetric
import FourierWitness
set_option maxHeartbeats 5000000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

def castQ (a : Fin 3→ℤ) : Q3 := (a 0,a 1,a 2)
def pointVal (p : Q3) (i : ℕ) : ℚ := if i=0 then p.1 else if i=1 then p.2.1 else p.2.2
def pack (v : ℕ→ℚ) : Q3 := (v 0,v 1,v 2)
def rowData (r : Row) : QRow := (castQ (coeffOf 3 r.terms),r.rhs)

theorem dot_comm (p q : Q3) : dotQ p q=dotQ q p := by unfold dotQ; ring

theorem lin_castQ (a : Fin 3→ℤ) (v : ℕ→ℚ) : lin v (denseTerms a)=dotQ (castQ a) (pack v) := by
  rw [lin_dense]
  simp [qform,Fin.sum_univ_succ,dotQ,castQ,pack,add_assoc]

theorem row_as_dot (v : ℕ→ℚ) (r : Row) (W : ∀ t∈r.terms,t.1<3) :
    lin v r.terms=rowValue (rowData r) (pack v) := by
  rw [sparse_lin r.terms W]
  simp [qform,Fin.sum_univ_succ,rowValue,rowNorm,rowData,dotQ,castQ,pack,add_assoc]

theorem pack_pointVal (p : Q3) : pack (pointVal p)=p := by
  apply extQ <;> simp [pack,pointVal]

theorem pack_exact (base : List Row) (W : wellScoped 3 base) (v : ℕ→ℚ) :
    Feas (base.map rowData) (pack v) ↔ System v base := by
  simp only [Feas,List.forall_mem_map]
  refine forall_congr' (fun r=>forall_congr' (fun R=>?_))
  rw [← row_as_dot v r (W r R)]
  rfl

theorem bounded_points (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) : QBound (base.map rowData) := by
  obtain ⟨K,H,T⟩ := B
  refine ⟨K,H,?_⟩
  intro p P
  have V : Feas (base.map rowData) (pack (pointVal p)) := (pack_pointVal p).symm ▸ P
  have E := T (pointVal p) ((pack_exact base W (pointVal p)).mp V)
  exact ⟨E 0 (show 0<3 by decide),E 1 (show 1<3 by decide),E 2 (show 2<3 by decide)⟩

def subQ (p q : Q3) : Q3 := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def differences (vs : List Q3) : List Q3 := vs.flatMap fun p=>vs.map (subQ p)

theorem dot_sub (a p q : Q3) : dotQ a (subQ p q)=dotQ a p-dotQ a q := by
  unfold dotQ subQ
  ring

def Narrow (ds : List Q3) (k : ℚ) (a : Q3) : Prop :=
  ∀ d∈ds,|dotQ d a|<k

theorem vertices_exact_width (base : List Row) (W : wellScoped 3 base)
    (B : BoundedRelaxation ⟨3,base⟩) (F : RationalFeasible base) (a : Fin 3→ℤ) (k : ℚ) :
    Narrow (differences (vertices (base.map rowData))) k (castQ a) ↔
      ∃ l u, (normalBand base a).lower=some l ∧ (normalBand base a).upper=some u ∧ l≤u ∧ u-l<k := by
  let band := normalBand base a
  obtain ⟨l,u,L,U,J⟩ := normalBand_bounds a base W F B
  have Emp := normalBand_nonempty a base W F
  have exactBand z : band.Contains z ↔ ∃ v,System v base ∧ z=lin v (denseTerms a) :=
    by
      change (directionBand ⟨3,base⟩ (denseTerms a)).Contains z ↔ _
      simpa only [eq_comm] using directionBand_exact ⟨3,base⟩ _ W (dense_scope a) z
  have reach (z : ℚ) (A : l≤z) (C : z≤u) : ∃ v,System v base ∧ z=lin v (denseTerms a) := by
    apply (exactBand z).mp
    change band.lower=some l at L
    change band.upper=some u at U
    change band.empty=false at Emp
    simp [RationalBand.Contains,band.consistent Emp,L,U,A,C]
  constructor
  · intro H
    obtain ⟨x,X,Ex⟩ := reach u J le_rfl
    obtain ⟨y,Y,Ey⟩ := reach l le_rfl J
    have Bd := bounded_points base W B
    obtain ⟨p,P,E⟩ := vertex_dominates _ Bd (pack x) (castQ a) ((pack_exact base W x).mpr X)
    obtain ⟨q,Q,G⟩ := vertex_dominates _ Bd (pack y) (negateQ (castQ a)) ((pack_exact base W y).mpr Y)
    rw [lin_castQ] at Ex Ey
    have negL (z : Q3) : dotQ (negateQ (castQ a)) z = -dotQ (castQ a) z := by
      rw [dot_comm, dot_negate, dot_comm z]
    rw [negL,negL] at G
    have S := H _ (List.mem_flatMap.mpr ⟨p,P,List.mem_map.mpr ⟨q,Q,rfl⟩⟩)
    rw [dot_comm (subQ p q),dot_sub] at S
    exact ⟨l,u,L,U,J,by linarith only [(abs_lt.mp S).2,E,G,Ex,Ey]⟩
  · rintro ⟨l',u',L',U',_,K⟩
    have E := Option.some.inj (L.symm.trans L')
    have G := Option.some.inj (U.symm.trans U')
    subst l'
    subst u'
    intro d D
    obtain ⟨p,P,Ds⟩ := List.mem_flatMap.mp D
    obtain ⟨q,Q,rfl⟩ := List.mem_map.mp Ds
    have inBand (z : Q3) (Z : z∈vertices (base.map rowData)) : band.Contains (dotQ (castQ a) z) := by
      have V : Feas (base.map rowData) (pack (pointVal z)) := (pack_pointVal z).symm ▸ vertex_admissible _ _ Z
      refine (exactBand _).mpr ⟨pointVal z,(pack_exact base W _).mp V,?_⟩
      rw [lin_castQ,pack_pointVal]
    have Ip := inBand p P
    have Iq := inBand q Q
    rw [dot_comm (subQ p q),dot_sub,abs_lt]
    have PL := Ip.2.1 l L
    have PU := Ip.2.2 u U
    have QL := Iq.2.1 l L
    have QU := Iq.2.2 u U
    exact ⟨by linarith only [PL,QU,K],by linarith only [PU,QL,K]⟩

#print axioms vertices_exact_width
end BurningVerified.Symbolic.Refute.Spatial
