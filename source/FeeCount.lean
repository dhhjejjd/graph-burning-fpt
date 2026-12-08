import StreamWire
import FastBandCount
set_option maxHeartbeats 4000000
namespace BurningVerified.Symbolic.FastMatrix
open CapacityList BurningBand

def feeAlphabet (a : ℕ) := 2^110*a^16

theorem tailLimit_bound_explicit (p q : ℕ) :
    tailLimit p q≤2^50*(p+q+1)^8 := by
  let a := p+q+1
  have A : 1≤a := by dsimp [a]; omega
  have J : a≤a^2 := by nlinarith
  have M : q+p*(64*a+3)≤68*a^2 := by
    have P : p≤a := by dsimp [a]; omega
    have Q : q≤a := by dsimp [a]; omega
    have K := Nat.mul_le_mul_right (64*a+3) P
    nlinarith
  have U : p+tripleHoles p q+2≤72*a^2 := by
    change p+(q+p*(64*a+3))+2≤72*a^2
    have P : p+2≤2*a := by dsimp [a]; omega
    nlinarith
  have V := Nat.pow_le_pow_left U 2
  have Y : 4096*(p+tripleHoles p q+2)^2≤2^25*a^4 := by
    calc
      _ ≤ 4096*(72*a^2)^2 := Nat.mul_le_mul_left _ V
      _ = (4096*72^2)*a^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  apply (tailLimit_polynomial p q).trans
  apply max_le
  · change (64*a)^2≤2^50*a^8
    calc
      _ = 4096*a^2 := by ring
      _ ≤ 2^50*a^8 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right A (by decide))
  · have T := Nat.pow_le_pow_left Y 2
    exact T.trans_eq (by ring)

theorem packing_caps (m p q : ℕ) :
    packCap m p q≤2^101*(p+q+1)^16 ∧
    packBound m p q≤2^100*(p+q+1)^16 := by
  let a := p+q+1
  have A : 1≤a := by dsimp [a]; omega
  have L := tailLimit_bound_explicit p q
  have T : (tailLimit p q)^2≤2^100*a^16 :=
    (Nat.pow_le_pow_left L 2).trans_eq (by ring)
  have P : 1≤a^16 := one_le_pow₀ A
  cases E : packFlag m p q with
  | false =>
    have G : m < tailLimit p q := by
      rw [packFlag_exact] at E
      exact Nat.lt_of_not_ge (of_decide_eq_false E)
    have K := (Nat.pow_le_pow_left G.le 2).trans T
    simp only [packCap,packBound,E,Bool.false_eq_true,if_false]
    change m^2+1≤2^101*a^16 ∧ m^2≤2^100*a^16
    exact ⟨by omega,K⟩
  | true =>
    simp only [packCap,packBound,E,if_true]
    have H : tinyLimit p q≤2^100*a^16 := by
      change (64*a)^2≤_
      calc
        _ = 4096*a^2 := by ring
        _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right A (by decide))
    exact ⟨H.trans (Nat.mul_le_mul_right _ (by decide)),H⟩

theorem options_count (b : Bool) (cap : ℕ) :
    (options b cap).length≤cap+1 := by cases b <;> simp [options]

theorem enumerate_count {α : Type*} (values : List α) (n : ℕ) :
    (enumerate values n).length=values.length^n := by
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    simp [enumerate,List.length_flatMap,List.map_const',List.sum_replicate,ih,Nat.pow_succ']

theorem feeAlphabet_mono {a b : ℕ} (H : a≤b) :
    feeAlphabet a≤feeAlphabet b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H _)

theorem flat_length_bound {α β : Type*} (l : List α) (f : α→List β) (k : Nat)
    (V : ∀ a∈l,(f a).length≤k) : (l.flatMap f).length≤l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have A := V a (by simp)
    have B := ih (fun x X=>V x (List.mem_cons_of_mem _ X))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem feeChoices_count (m q p : ℕ) :
    (feeChoices m q p).length≤feeAlphabet (p+q+1)^(p+q) := by
  let a := p+q+1
  let X := feeAlphabet a
  have A : 1≤a := by dsimp [a]; omega
  have R : a≤a^16 := by
    have V := Nat.pow_le_pow_right A (show 1≤16 by decide)
    simpa using V
  have S : packCap m p q≤2^101*a^16 ∧ packBound m p q≤2^100*a^16 := packing_caps m p q
  have M : (options (packFlag m p q) (packCap m p q)).length≤X := by
    apply (options_count _ _).trans
    change _≤2^110*a^16
    omega
  have F (sig : Fin p→Option Nat) : (options true (bandCap m sig q)).length≤X := by
    apply (options_count _ _).trans
    have B : (fixed sig).length≤p := by
      simpa [fixed] using (List.length_filterMap_le (f:=sig) (l:=List.finRange p))
    have K : bandCap m sig q≤packBound m p q+(fixed sig).length+q := by
      unfold bandCap
      exact (min_le_right _ _).trans (by omega)
    change _≤2^110*a^16
    dsimp [a] at *
    omega
  unfold feeChoices
  have U (sig : Fin p→Option Nat) :
      ((enumerate (options true (bandCap m sig q)) q).filterMap
        (fun tau=>(solve m q (packBound m p q) (lowBlocked tau) (profileOf (fixed sig))).map
          (feeRows m sig tau))).length≤ X^q := by
    refine (List.length_filterMap_le _ _).trans ?_
    rw [enumerate_count]
    exact Nat.pow_le_pow_left (F sig) _
  rw [Nat.pow_add]
  refine (flat_length_bound _ _ (X^q) (fun sig _=>U sig)).trans ?_
  rw [enumerate_count]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left M _)

#print axioms feeChoices_count
end BurningVerified.Symbolic.FastMatrix
