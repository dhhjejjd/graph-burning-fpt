import FeeCount
set_option maxHeartbeats 3800000
namespace BurningVerified.Symbolic.FastMatrix
open CapacityList

theorem feeAlphabet_ge_seven (a : Nat) (A : 1≤a) : 7*a≤feeAlphabet a := by
  have R : a≤a^16 := by simpa using Nat.pow_le_pow_right A (show 1≤16 by decide)
  exact Nat.mul_le_mul (by decide) R

theorem schedule_count_explicit (G : Corridors (Fin h) (Fin c)) (m : Nat) :
    (schedule G m).length≤feeAlphabet (h+Thin.dim G+1)^(5*(h+Thin.dim G+1)) := by
  let p := Thin.dim G
  let a := h+p+1
  let X := feeAlphabet a
  have A : 1≤a := by dsimp [a]; omega
  have J : 7*a≤X := feeAlphabet_ge_seven _ A
  have X0 : 0<X := by omega
  have U (q : Nat) (Q : q∈List.range (min h m+1)) :
      ((thinLayouts G q).flatMap fun tag =>
        let offers := geometry G tag
        let base := baseRows G m tag ++ markRows tag
        (List.finRange q).permutations.flatMap fun order =>
          offers.flatMap fun C =>
            (feeChoices m q p).map fun D =>
              (⟨q,base ++ orderRows order ++ C ++ D⟩ : System G)).length≤X^(5*a-1) := by
    have Qh : q≤h := (Nat.lt_succ_iff.mp (List.mem_range.mp Q)).trans (min_le_left _ _)
    have Fa : feeAlphabet (p+q+1)≤X := feeAlphabet_mono (by dsimp [a]; omega)
    have FC := (feeChoices_count m q p).trans (Nat.pow_le_pow_left Fa _)
    have Gc (tag : Fin q→Tag h c) :
        (geometry G tag).length≤X^(h+q+2*p) := by
      refine (geometry_width_bound G tag (gapEdges G)).trans (Nat.pow_le_pow_left ?_ _)
      dsimp [a] at J
      omega
    have Tc : (thinLayouts G q).length≤X^q := by
      rw [thinLayouts_length]
      have H : G.longCount=p := by simpa [p] using Fintype.card_congr (toAbstract G).symm
      rw [H]
      apply Nat.pow_le_pow_left
      dsimp [a] at J
      omega
    have Pc : (List.finRange q).permutations.length≤X^q := by
      rw [List.length_permutations,List.length_finRange]
      apply (Nat.factorial_le_pow _).trans
      apply Nat.pow_le_pow_left
      dsimp [a] at J
      omega
    have F1 (tag : Fin q→Tag h c) (order : List (Fin q)) :
        ((geometry G tag).flatMap fun C =>
          (feeChoices m q p).map fun D =>
            (⟨q,baseRows G m tag ++ markRows tag ++ orderRows order ++ C ++ D⟩ : System G)).length
          ≤X^(h+q+2*p)*X^(p+q) := by
      refine (flat_length_bound _ _ (X^(p+q)) ?_).trans (Nat.mul_le_mul_right _ (Gc tag))
      intro C _
      simpa only [List.length_map] using FC
    have F2 (tag : Fin q→Tag h c) :
        ((List.finRange q).permutations.flatMap fun order =>
          (geometry G tag).flatMap fun C=>
            (feeChoices m q p).map fun D =>
            (⟨q,baseRows G m tag ++ markRows tag ++ orderRows order ++ C ++ D⟩ : System G)).length
          ≤ X^q*(X^(h+q+2*p)*X^(p+q)) := by
      exact (flat_length_bound _ _ _ (fun order _=>F1 tag order)).trans (Nat.mul_le_mul_right _ Pc)
    refine (flat_length_bound _ _ _ (fun tag _=>F2 tag)).trans ?_
    refine (Nat.mul_le_mul_right _ Tc).trans ?_
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right X0
    dsimp [a]
    omega
  unfold schedule
  refine (flat_length_bound _ _ _ U).trans ?_
  rw [List.length_range]
  have K : min h m+1≤X := by
    have R := min_le_left h m
    dsimp [a] at J
    omega
  refine (Nat.mul_le_mul_right _ K).trans ?_
  rw [← Nat.pow_succ']
  have T : 0<5*a := by omega
  exact Nat.pow_le_pow_right X0 (by omega)

theorem matrices_count_explicit (G : Corridors (Fin h) (Fin c)) (m : Nat) :
    (matrices G m).length≤feeAlphabet (h+Thin.dim G+1)^(5*(h+Thin.dim G+1)) := by
  simpa [matrices] using schedule_count_explicit G m

#print axioms matrices_count_explicit
end BurningVerified.Symbolic.FastMatrix
