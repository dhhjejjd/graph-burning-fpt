import CompactOdd
import Mathlib.Data.Nat.Log

namespace BurningVerified.CapacityList
open BurningPartition

def quadraticExponent (p q : ℕ) : ℕ := 10+2*Nat.clog 2 (p+q+2)

theorem quadraticExponent_data (p q : ℕ) :
    quadraticExponent p q≤explicitBound p q ∧
    admissible p q (quadraticExponent p q) ∧
    2*2^(quadraticExponent p q) ≤ 8192*(p+q+2)^2 := by
  let s := p+q+2
  let b := Nat.clog 2 s
  let n := 10+2*b
  let u : ℕ := 2^b
  have S : 2≤s := by dsimp [s]; omega
  have U : s≤u := Nat.le_pow_clog (by decide) s
  have powDom (j : ℕ) : j+1≤(2:ℕ)^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have B : b≤s := (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := powDom s; omega)
  have Pos : 0<b := by
    by_contra! Z
    have L : b=0 := by omega
    have Q : u=1 := by simp [u,L]
    omega
  have T : u<2*s := by
    have Less : (2:ℕ)^(b-1)<s := Nat.pow_pred_clog_lt_self (b:=2) (x:=s) (by decide) (by omega)
    have E : b=b-1+1 := by omega
    calc
      u = (2:ℕ)^(b-1+1) := congrArg ((2:ℕ)^·) E
      _ < 2*s := by rw [Nat.pow_succ]; omega
  have M : 2*2^n=2048*u^2 := by
    change 2*(2:ℕ)^(10+2*b)=2048*((2:ℕ)^b)^2
    rw [Nat.pow_add,mul_comm 2 b,Nat.pow_mul]
    norm_num
    ring
  have Div : (2*2^n)/4=512*u^2 := by rw [M]; omega
  have Mid : s^2≤u^2 := Nat.pow_le_pow_left U 2
  have High : u^2≤(2*s)^2 := Nat.pow_le_pow_left T.le 2
  have pS : p≤s := by dsimp [s]; omega
  have qS : q≤s := by dsimp [s]; omega
  have SB : 2*s≤s^2 := by
    have := Nat.mul_le_mul_left s S
    nlinarith
  have Up : n+1≤11+2*s := by dsimp [n]; omega
  have Mul : p*(24*(n+1)+1)≤s*(265+48*s) :=
    Nat.mul_le_mul pS (by omega)
  change n≤128*s ∧ admissible p q n ∧ 2*2^n≤8192*s^2
  refine ⟨by dsimp [n]; omega,?_,?_⟩
  · unfold admissible
    rw [show p+1+q+1=s by dsimp [s]; omega,Div,M]
    exact ⟨by omega,by omega,by nlinarith⟩
  · rw [M]
    nlinarith

theorem find_le_candidate (xs : List ℕ) (P : ℕ → Bool)
    (S : xs.Pairwise (·≤·)) (c : ℕ) (C : c∈xs) (Q : P c=true) :
    ∃ n, xs.find? P=some n ∧ n≤c := by
  induction xs with
  | nil => simp at C
  | cons x xs ih =>
    obtain ⟨A,T⟩ := List.pairwise_cons.mp S
    by_cases E : P x=true
    · refine ⟨x,List.find?_cons_of_pos E,?_⟩
      rcases List.mem_cons.mp C with rfl|H
      · rfl
      · exact A _ H
    · have M : c∈xs := by
        rcases List.mem_cons.mp C with rfl|H
        · contradiction
        · exact H
      obtain ⟨n,H,V⟩ := ih T M
      exact ⟨n,by rwa [List.find?_cons_of_neg E],V⟩

theorem chosen_cutoff_quadratic (p q : ℕ) :
    2*2^(findExponent p q)≤8192*(p+q+2)^2 := by
  obtain ⟨L,A,T⟩ := quadraticExponent_data p q
  let c := quadraticExponent p q
  have S : (List.range (explicitBound p q+1)).Pairwise (·≤·) :=
    List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)
  obtain ⟨n,E,B⟩ := find_le_candidate _ (fun i => decide (admissible p q i))
    S c (List.mem_range.mpr (by omega)) (decide_eq_true A)
  unfold findExponent
  rw [E]
  change 2*2^n ≤ _
  calc
    _ ≤ 2*2^c := Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_iff_right (by decide)).mpr B)
    _ ≤ _ := T

#print axioms chosen_cutoff_quadratic
end BurningVerified.CapacityList
