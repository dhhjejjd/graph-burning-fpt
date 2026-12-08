import FastMatrixEmit
import RefuteComplete
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList
variable {h c q m : ℕ} {G : Corridors (Fin h) (Fin c)}

theorem bounded_in_schedule {s : System G} (S : s∈schedule G m)
    (v : BandVar s.1 (Thin.dim G)→ℤ) (W : AndGuards v s.2) :
    ∀ i, -(RawBox G m:ℤ)≤v i ∧ v i≤(RawBox G m:ℤ) := by
  simp only [schedule,List.mem_flatMap,List.mem_map] at S
  obtain ⟨n,N,tag,T,is,P,gs,C,hs,F,rfl⟩ := S
  change AndGuards v _ at W
  simp only [andAppend] at W
  obtain ⟨⟨⟨⟨B,Z⟩,O⟩,J⟩,D⟩ := W
  have E := base_nat G m tag v B
  let x := xNat v
  let r := rNat v
  let z := zNat v
  change bandVal x r z=v at E
  rw [← E] at B Z J ⊢
  obtain ⟨V,X,R,L,K⟩ := (base_exact G m tag x r z).mp B
  have U := ((geometryMenus_exact G V z (gapEdges G)).mp
    ((chooseMenus_exact _ _).mp ⟨gs,C,J⟩)).2
  have small (j : Fin (Thin.dim G)) (side : Bool) (w : ℕ)
      (H : w=0 ∨ ∃ b∈layout tag, OneSide G b (layoutVal x r) (gapEdges G j) side w) :
      w≤G.len (gapEdges G j)-1 := by
    rcases H with rfl|⟨_,_,W⟩
    · exact Nat.zero_le _
    · exact W.1
  have H (j : Fin (Thin.dim G)) (k : Fin 3) : z j k≤G.len (gapEdges G j)-1 := by
    fin_cases k
    · exact small j false _ (U j).1
    · exact small j true _ (U j).2
    · exact L j
  have castBound (a : ℕ) (A : a≤RawBox G m) :
      -(RawBox G m:ℤ)≤(a:ℤ) ∧ (a:ℤ)≤(RawBox G m:ℤ) := by exact ⟨by omega,by exact_mod_cast A⟩
  intro i
  cases i with
  | inr k =>
    obtain ⟨j,k⟩ := k
    exact castBound _ ((H j k).trans ((Nat.sub_le _ _).trans (le_rawbox G m _)))
  | inl b =>
    obtain ⟨i,b⟩ := b
    cases b with
    | true =>
      have M : m≤RawBox G m := by unfold RawBox; omega
      exact castBound _ ((R i).le.trans M)
    | false =>
      apply castBound
      cases A : tag i with
      | inr e => exact (V i e A).le.trans (le_rawbox G m e)
      | inl a =>
        have C := (andFlat _ _ _).mp Z i (List.mem_finRange i)
        simp only [A] at C
        have O : (x i:ℤ)≤0 := C (gx i,.lit 0) (by simp)
        change x i≤RawBox G m
        omega

def boxMatrix (m : ℕ) (s : System G) : Numbered :=
  Refute.addBox (toNumbered (compileSystem s.2)) (fun _ => RawBox G m)

theorem boxMatrix_exact {s : System G} (S : s∈schedule G m) :
    (∃ xs, check (boxMatrix m s) xs=true) ↔ satisfies s := by
  let rows := compileSystem s.2
  constructor
  · rintro ⟨xs,X⟩
    have Y := ((Refute.check_addBox_iff _ _ _).mp X).1
    have H := ((check_iff _ _).mp Y).2
    obtain ⟨v,V⟩ := (number_feasible_iff rows).mp ⟨_,H⟩
    exact ⟨v,(compileSystem_exact _ _).mp V⟩
  · rintro ⟨v,V⟩
    let xs := (labels rows).map v
    have A := normalized_model_complete rows v ((compileSystem_exact v s.2).mpr V)
    have M := bounded_in_schedule S v V
    refine ⟨xs,(Refute.check_addBox_iff _ _ _).mpr ⟨A,?_⟩⟩
    intro j _
    unfold modelVal xs
    rw [List.getElem?_map]
    cases (labels rows)[j]? with
    | none => simp
    | some i => exact M i

theorem dedup_nodup {α : Type*} [BEq α] [LawfulBEq α] : (xs : List α) → xs.eraseDups.Nodup
  | [] => List.nodup_nil
  | i::is => by
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨by simp, dedup_nodup _⟩
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem boxMatrix_width (s : System G) :
    (boxMatrix m s).width ≤ 2*s.1+3*Thin.dim G := by
  change (labels (compileSystem s.2)).length≤_
  let l := labels (compileSystem s.2)
  have E : l.toFinset.card=l.length := List.toFinset_card_of_nodup (@dedup_nodup _ instBEqOfDecidableEq (by infer_instance) _)
  change l.length≤_
  rw [← E]
  have H := Finset.card_le_univ l.toFinset
  simpa [BandVar,Key,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm] using H

theorem boxMatrix_scoped (s : System G) :
    Refute.wellScoped (boxMatrix m s).width (boxMatrix m s).rows :=
  Refute.scoped_addBox _ _ (fun _ R _ T => column_valid _ R T)

#print axioms boxMatrix_exact
#print axioms boxMatrix_width
end BurningVerified.Symbolic.FastMatrix
