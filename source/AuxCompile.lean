import ChartPure
set_option maxHeartbeats 4500000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar _root_.BurningVerified.Symbolic.Refute.Lattice

def chartLowSystem {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1))
    (a : Fin (n+1)→ℤ) : Numbered :=
  let b := primitiveNormal a
  let lo := ceilR (chartRange C b).1
  ⟨n+1,low (denseTerms b) (lo-1)::base⟩

def chartHighSystem {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1))
    (a : Fin (n+1)→ℤ) : Numbered :=
  let b := primitiveNormal a
  let lo := ceilR (chartRange C b).1
  let hi := (chartRange C b).2.floor
  ⟨n+1,windowEnd b base lo (windowCount lo hi)⟩

def chartPureCompile {n : ℕ} (leaf : Numbered→Option (List Use)) (solve : Numbered→Option Proof)
    (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) : Option Proof :=
  if checkSimplexBox base C && checkAuxDirection C a T then do
    let lo ← leaf (chartLowSystem base C a)
    let hi ← leaf (chartHighSystem base C a)
    let children ← (chartChildren base C a).mapM solve
    pureWindowN (primitiveNormal a) base (ceilR (chartRange C (primitiveNormal a)).1) lo hi children
  else none

theorem chartPureCompile_sound {n : ℕ} (leaf : Numbered→Option (List Use)) (solve : Numbered→Option Proof)
    (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ) (p : Proof)
    (E : chartPureCompile leaf solve base C a T=some p) :
    checkNumbered ⟨n+1,base⟩ p=true ∧ purePlanarTree p=true ∧
      ∃ ps, (chartChildren base C a).mapM solve=some ps ∧
      ps.length≤4*(n+1)*T+1 ∧
      (proofShape p).leaves=leafSum ps+2 ∧ (proofShape p).nodes=nodeSum ps+ps.length+3 := by
  unfold chartPureCompile at E
  split at E
  · rename_i H
    obtain ⟨l,_,E⟩ := Option.bind_eq_some_iff.mp E
    obtain ⟨r,_,E⟩ := Option.bind_eq_some_iff.mp E
    obtain ⟨ps,S,P⟩ := Option.bind_eq_some_iff.mp E
    obtain ⟨A,B,L,N⟩ := pureWindowN_checked _ _ _ _ _ _ p P
    have X := (mapM_length _ _ _ S).trans_le
      (chartChildren_count base C a T (Bool.and_eq_true_iff.mp H).2)
    exact ⟨A,B,ps,S,X,L,N⟩
  · contradiction

theorem chartSystems_infeasible {n : ℕ} (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ)
    (S : checkSimplexBox base C=true) :
    ¬RationalFeasible (chartLowSystem base C a).rows ∧
      ¬RationalFeasible (chartHighSystem base C a).rows := by
  simp only [checkSimplexBox,Bool.and_eq_true] at S
  let b := primitiveNormal a
  let l := (chartRange C b).1
  let u := (chartRange C b).2
  have G : l≤u := by
    unfold l u chartRange
    dsimp only
    linarith only [projectionRadius_nonneg C b]
  exact interval_tails b base l u G (chartRange_covers _ _ _ S.1.1.2)

theorem checked_pure_mapM (solve : Numbered→Option Proof) (cs : List Numbered)
    (S : ∀ c∈cs,∃ p,solve c=some p ∧ checkNumbered c p=true ∧ purePlanarTree p=true) :
    ∃ ps,cs.mapM solve=some ps ∧ ps.length=cs.length ∧
      List.Forall₂ (fun c p=>checkNumbered c p=true ∧ purePlanarTree p=true) cs ps := by
  induction cs with
  | nil => exact ⟨[],rfl,rfl,.nil⟩
  | cons c cs ih =>
    obtain ⟨p,P,C,D⟩ := S c (by simp)
    obtain ⟨ps,E,J,F⟩ := ih (fun d D=>S d (List.mem_cons_of_mem _ D))
    exact ⟨p::ps,by simp [List.mapM_cons,P,E],by simp [J],.cons ⟨C,D⟩ F⟩

theorem chartPureCompile_total {n : ℕ} (leaf : Numbered→Option (List Use)) (solve : Numbered→Option Proof)
    (base : List Row) (C : AffineBoxUse (n+1)) (a : Fin (n+1)→ℤ) (T : ℕ)
    (S : checkSimplexBox base C=true) (D : checkAuxDirection C a T=true)
    (F : ∀ A, wellScoped A.width A.rows → ¬RationalFeasible A.rows →
      ∃ us,leaf A=some us ∧ checkNumbered A (.close us)=true)
    (K : ∀ c∈chartChildren base C a,∃ p,solve c=some p ∧ checkNumbered c p=true ∧ purePlanarTree p=true) :
    ∃ p,chartPureCompile leaf solve base C a T=some p := by
  let b := primitiveNormal a
  let lo := ceilR (chartRange C b).1
  let hi := (chartRange C b).2.floor
  let sz := windowCount lo hi
  have S' := S
  simp only [checkSimplexBox,Bool.and_eq_true] at S'
  have W := (scoped_exact _ _).mp S'.1.1.1
  have Q := chartSystems_infeasible base C a S
  have R₁ : wellScoped (n+1) (chartLowSystem base C a).rows := addScopedRow W _ (dense_scope b)
  have R₂ : wellScoped (n+1) (chartHighSystem base C a).rows := end_scope b base lo sz W
  obtain ⟨l,L,L'⟩ := F (chartLowSystem base C a) R₁ Q.1
  obtain ⟨r,R,R'⟩ := F (chartHighSystem base C a) R₂ Q.2
  obtain ⟨ps,E,J,N⟩ := checked_pure_mapM solve (chartChildren base C a) K
  change ps.length=(windowChildren b base lo sz).length at J
  rw [children_length] at J
  change checkNumbered ⟨n+1,windowEnd b base lo sz⟩ (.close r)=true at R'
  change List.Forall₂ _ (windowChildren b base lo sz) ps at N
  rw [← J] at R' N
  obtain ⟨p,P⟩ := pureWindowN_total b base lo l r ps W (checkAuxDirection_sound C a T D).1 L' R' N
  exact ⟨p,by simp [chartPureCompile,S,D,L,R,E,P,b,lo]⟩

def auxPureRefute {n : ℕ} (oracle : Numbered→Option (List ℤ)) (leaf : Numbered→Option (List Use))
    (solve : Numbered→Option Proof) (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ) : Option Proof := do
  let a ← proposeAuxDirection oracle C T
  chartPureCompile leaf solve base C a T

theorem auxPureRefute_sound {n : ℕ} (oracle : Numbered→Option (List ℤ)) (leaf : Numbered→Option (List Use))
    (solve : Numbered→Option Proof) (base : List Row) (C : AffineBoxUse (n+1)) (T : ℕ) (p : Proof)
    (H : auxPureRefute oracle leaf solve base C T=some p) :
    checkNumbered ⟨n+1,base⟩ p=true ∧ purePlanarTree p=true := by
  obtain ⟨a,_,H⟩ := Option.bind_eq_some_iff.mp H
  exact ⟨(chartPureCompile_sound leaf solve base C a T p H).1,
    (chartPureCompile_sound leaf solve base C a T p H).2.1⟩

#print axioms chartPureCompile_total
#print axioms chartPureCompile_sound
#print axioms auxPureRefute_sound
end BurningVerified.Symbolic.Refute.Transport
