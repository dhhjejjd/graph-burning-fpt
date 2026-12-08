import TreeBudget
set_option maxHeartbeats 4700000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar Refute.Fourier

def boundedSweep (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (G : Corridors (Fin h) (Fin p)) (m : ℕ) : Option (List Proof) :=
  (matrices G m).mapM (fun A=>boundedTree (cubicLevelCap c) plan leaf A.width A.rows)

theorem boundedSweep_sound (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (G : Corridors (Fin h) (Fin p)) (m : ℕ) (ps : List Proof)
    (H : boundedSweep c plan leaf G m=some ps) : refute G m ps=true := by
  have L (ms : List Numbered) (ps : List Proof)
      (E : ms.mapM (fun A=>boundedTree (cubicLevelCap c) plan leaf A.width A.rows)=some ps) :
      scan id ms ps=true := by
    induction ms generalizing ps with
    | nil => cases E; rfl
    | cons A ms ih =>
      simp only [List.mapM_cons] at E
      obtain ⟨p,PP,E⟩ := Option.bind_eq_some_iff.mp E
      obtain ⟨ps,RR,E⟩ := Option.bind_eq_some_iff.mp E
      cases E
      have J := (boundedTree_checked _ _ _ A.width A.rows p PP).1
      have K : (⟨A.width,A.rows⟩ : Numbered)=A := by cases A; rfl
      rw [K] at J
      simp [scan,J,ih _ RR]
  have E := L _ _ H
  rwa [matrices,scan_map_eq] at E

theorem boundedSweep_complete (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (P : PlannerReady (cubicLevelCap c) plan) (F : LeafReady leaf) (G : Corridors (Fin h) (Fin p))
    (m : ℕ) (N : ¬BandSymbolicFeasible G m) :
    ∃ ps,boundedSweep c plan leaf G m=some ps := by
  apply Exists.imp (fun ps (X : _ ∧ _ ∧ _) => X.1) (checked_mapM _ (matrices G m) ?_)
  intro A X
  obtain ⟨s,S,rfl⟩ := List.mem_map.mp X
  have W := boxMatrix_scoped (m:=m) s
  have B : BoundedRelaxation (boxMatrix m s) := rational_addBox _ _
  have K : ¬∃ xs,check (boxMatrix m s) xs=true := fun H =>
    N ((matrices_exact G m).mp ⟨boxMatrix m s,X,H⟩)
  obtain ⟨q,Q⟩ := boundedTree_total _ plan leaf P F _ _ W B K
  refine ⟨q,Q,?_⟩
  have E := (boundedTree_checked _ _ _ _ _ q Q).1
  let A := boxMatrix m s
  have J : (⟨A.width,A.rows⟩ : Numbered)=A := by cases A; rfl
  change checkNumbered A q=true
  rwa [J] at E

theorem boundedSweep_exact (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (P : PlannerReady (cubicLevelCap c) plan) (F : LeafReady leaf) (G : Corridors (Fin h) (Fin p))
    (m : ℕ) :
    (∃ ps,boundedSweep c plan leaf G m=some ps) ↔ ¬BandSymbolicFeasible G m := by
  constructor
  · rintro ⟨ps,Q⟩
    exact refute_sound G m ps (boundedSweep_sound _ _ _ _ _ _ Q)
  · exact boundedSweep_complete c plan leaf P F G m

theorem mapM_nodes_bound (f : Numbered→Option Proof) (ms : List Numbered) (ps : List Proof) (K : ℕ)
    (H : ms.mapM f=some ps) (B : ∀ A∈ms,∀ p,f A=some p → (proofShape p).nodes≤K) :
    nodeSum ps≤ms.length*K := by
  induction ms generalizing ps with
  | nil => cases H; simp [nodeSum]
  | cons A ms ih =>
    simp only [List.mapM_cons] at H
    obtain ⟨p,P,H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨ps,Q,H⟩ := Option.bind_eq_some_iff.mp H
    cases H
    have J := B A (by simp) p P
    have L := ih ps Q (fun A X=>B A (List.mem_cons_of_mem _ X))
    simp only [nodeSum,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at L ⊢
    omega

theorem boundedSweep_nodes (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (G : Corridors (Fin h) (Fin p)) (m : ℕ) (ps : List Proof) (D : ℕ)
    (W : ∀ A∈matrices G m,A.width≤D)
    (H : boundedSweep c plan leaf G m=some ps) :
    nodeSum ps≤(matrices G m).length*(2*(cubicBudgetBase c D)^D) := by
  refine mapM_nodes_bound _ _ _ _ H ?_
  intro A M p E
  have Q := (cubic_cert_bound c A.width D (W A M) plan leaf A.rows p E).2.2.2
  omega

#print axioms boundedSweep_exact
#print axioms boundedSweep_nodes
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic Symbolic.FastMatrix Symbolic.Refute Symbolic.Refute.Transport

theorem leaf_bounded_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) (c : ℕ) (plan : PlanOracle) (leaf : LeafOracle)
    (P : PlannerReady (cubicLevelCap c) plan) (F : LeafReady leaf) :
    ∃ h p, ∃ C : Corridors (Fin h) (Fin p), ∃ iso : C.Vertex ≃ V,
      (∀ u v,C.Edge u v ↔ G.Adj (iso u) (iso v)) ∧
      ∀ m,
        let D := 63*maxLeaves G+3
        (¬∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        ∃ ps,boundedSweep c plan leaf C m=some ps ∧ refute C m ps=true ∧
          nodeSum ps≤scheduleBudget (21*maxLeaves G+2)*(2*(cubicBudgetBase c D)^D) := by
  obtain ⟨h,p,C,iso,E,K⟩ := leaf_matrix_reduction_with_bounds G conn
  refine ⟨h,p,C,iso,E,?_⟩
  intro m
  obtain ⟨Count,Width,Exact⟩ := K m
  constructor
  · intro No
    have Neg : ¬BandSymbolicFeasible C m :=
      fun B=>No (Exact.mpr ((matrices_exact C m).mpr B))
    obtain ⟨ps,R⟩ := boundedSweep_complete c plan leaf P F C m Neg
    refine ⟨ps,R,boundedSweep_sound _ _ _ _ _ _ R,?_⟩
    exact (boundedSweep_nodes _ _ _ _ _ _ _ Width R).trans (Nat.mul_le_mul_right _ Count)
  · rintro ⟨ps,_,Q,_⟩ Yes
    exact refute_sound C m ps Q ((matrices_exact C m).mp (Exact.mp Yes))

#print axioms leaf_bounded_certificate
end BurningVerified.LeafBounds
