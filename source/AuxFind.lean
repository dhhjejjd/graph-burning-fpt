import AuxMatrix
open scoped BigOperators
set_option maxHeartbeats 4600000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

theorem matrix_model_equiv (A : Numbered) (xs : List ℤ) :
    check A xs=true ↔ xs.length=A.width ∧ System (fun i=>(modelVal xs i:ℚ)) A.rows := by
  rw [check_iff]
  apply and_congr_right
  intro _
  constructor
  · intro P r R
    unfold Holds
    rw [lin_int]
    exact_mod_cast P r R
  · intro P r R
    have H := P r R
    unfold Holds at H
    rw [lin_int] at H
    exact_mod_cast H

theorem selectedAux_sound {n : ℕ} (C : AffineBoxUse (n+1)) (T : ℕ) (i : Fin (n+1))
    (positive : Bool) (xs : List ℤ) (H : check (auxMatrix C T i positive) xs=true) :
    checkAuxDirection C (fun j=>modelVal xs j.val) T=true := by
  obtain ⟨S,Q⟩ := (auxMatrix_rational_exact C T i positive _).mp ((matrix_model_equiv _ _).mp H).2
  unfold checkAuxDirection
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.any_eq_true.mpr
    refine ⟨i,List.mem_finRange i,decide_eq_true ?_⟩
    intro E
    cases positive <;> norm_num [E] at S
  · exact List.all_eq_true.mpr (fun j _=>decide_eq_true (Q j))

theorem auxMatrix_seek_model {n : ℕ} (C : AffineBoxUse (n+1)) (T : ℕ) (a : Fin (n+1)→ℤ)
    (H : checkAuxDirection C a T=true) :
    ∃ A∈allAuxMatrices C T,check A (List.ofFn a)=true := by
  unfold checkAuxDirection at H
  have F := Bool.and_eq_true_iff.mp H
  obtain ⟨i,_,E⟩ := List.any_eq_true.mp F.1
  have I : a i≠0 := of_decide_eq_true E
  let positive := decide (0<a i)
  let A := auxMatrix C T i positive
  refine ⟨A,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩,?_⟩
  · cases E : positive <;> simp [A,E]
  apply (matrix_model_equiv A _).mpr
  refine ⟨by simp [A,auxMatrix],?_⟩
  apply (auxMatrix_rational_exact C T i positive _).mpr
  have J : (fun j : Fin (n+1)=>(modelVal (List.ofFn a) j.val:ℚ))=castNormal a := by
    funext j
    rw [model_ofFn]
    rfl
  constructor
  · rw [model_ofFn]
    by_cases B : 0<a i
    · simp only [positive,B,decide_true,if_true]
      exact_mod_cast (show (1:ℤ)≤a i by omega)
    · simp only [positive,B,decide_false,Bool.false_eq_true,if_false]
      exact_mod_cast (show a i≤(-1:ℤ) by omega)
  · rw [J]
    exact fun j=>of_decide_eq_true (List.all_eq_true.mp F.2 j (List.mem_finRange j))

theorem auxMatrices_iff {n : ℕ} (C : AffineBoxUse (n+1)) (T : ℕ) :
    (∃ A∈allAuxMatrices C T, ∃ xs,check A xs=true) ↔
      ∃ a : Fin (n+1)→ℤ,checkAuxDirection C a T=true := by
  constructor
  · rintro ⟨A,M,xs,X⟩
    rcases List.mem_flatMap.mp M with ⟨i,_,V⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at V
    rcases V with rfl|rfl
    · exact ⟨_,selectedAux_sound C T i false xs X⟩
    · exact ⟨_,selectedAux_sound C T i true xs X⟩
  · rintro ⟨a,H⟩
    obtain ⟨A,M,X⟩ := auxMatrix_seek_model C T a H
    exact ⟨A,M,_,X⟩

def proposeAuxDirection {n : ℕ} (oracle : Numbered→Option (List ℤ)) (C : AffineBoxUse (n+1))
    (T : ℕ) : Option (Fin (n+1)→ℤ) :=
  (allAuxMatrices C T).findSome? (fun A=>do
    let xs ← oracle A
    let a : Fin (n+1)→ℤ := fun j=>modelVal xs j.val
    if check A xs && checkAuxDirection C a T then some a else none)

theorem proposeAuxDirection_sound {n : ℕ} (oracle : Numbered→Option (List ℤ)) (C : AffineBoxUse (n+1))
    (T : ℕ) (a : Fin (n+1)→ℤ) (E : proposeAuxDirection oracle C T=some a) :
    checkAuxDirection C a T=true := by
  obtain ⟨_,_,A,_,H,_⟩ := List.findSome?_eq_some_iff.mp E
  dsimp only at H
  obtain ⟨xs,_,D⟩ := Option.bind_eq_some_iff.mp H
  split at D
  · rename_i K
    cases D
    exact (Bool.and_eq_true_iff.mp K).2
  · contradiction

theorem proposeAuxDirection_complete {n : ℕ} (oracle : Numbered→Option (List ℤ)) (C : AffineBoxUse (n+1))
    (T : ℕ) (O : ∀ A∈allAuxMatrices C T, (∃ xs,check A xs=true) →
      ∃ xs, oracle A=some xs ∧ check A xs=true)
    (H : ∃ a, checkAuxDirection C a T=true) :
    ∃ a,proposeAuxDirection oracle C T=some a := by
  obtain ⟨A,M,X⟩ := (auxMatrices_iff C T).mpr H
  obtain ⟨xs,Y,Z⟩ := O A M X
  have D : checkAuxDirection C (fun j=>modelVal xs j.val) T=true := by
    obtain ⟨i,_,J⟩ := List.mem_flatMap.mp M
    simp only [List.mem_cons,List.not_mem_nil,or_false] at J
    rcases J with rfl|rfl <;> exact selectedAux_sound C T i _ xs Z
  let f := fun A=>do
    let xs ← oracle A
    let a : Fin (n+1)→ℤ := fun j=>modelVal xs j.val
    if check A xs && checkAuxDirection C a T then some a else none
  by_contra! N
  have Q : (allAuxMatrices C T).findSome? f=none := by
    cases F : (allAuxMatrices C T).findSome? f with
    | none => rfl
    | some a => exact (N a F).elim
  have L := (List.findSome?_eq_none_iff.mp Q) A M
  simp [f,Y,Z,D] at L

#print axioms auxMatrices_iff
#print axioms proposeAuxDirection_sound
#print axioms proposeAuxDirection_complete
end BurningVerified.Symbolic.Refute.Transport
