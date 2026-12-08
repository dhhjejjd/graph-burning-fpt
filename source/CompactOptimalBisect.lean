import CompactOptimalWire
import Mathlib.Data.Nat.Log

namespace BurningVerified.Named
open Lean HistoryIO Symbolic.Refute

/-- Maintain checked positive evidence at the upper endpoint and a single
    checked negative proof immediately below the lower endpoint. -/
def bisect (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : List Proof) : Candidate × ℕ :=
  if L : lo<hi then
    let mid := lo+(hi-lo)/2
    match solveNamed (withBudget A mid) H with
    | .inl M =>
      let R := bisect A H lo mid M lower
      (R.1,R.2+1)
    | .inr N =>
      let R := bisect A H (mid+1) hi upper N
      (R.1,R.2+1)
  else (⟨hi,upper,lower⟩,0)
termination_by hi-lo
decreasing_by all_goals omega

def AcceptedAt (A : RawInput) (H : 0<A.names.size) (k : ℕ) (M : ModelCert) : Prop :=
  ((withBudget A k).compress H).compact.accept M=true

theorem bisect_valid (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : List Proof) (B : lo≤hi)
    (U : AcceptedAt A H hi upper) (L : Prior A lo lower) :
    let c := (bisect A H lo hi upper lower).1
    lo≤c.rounds ∧ c.rounds≤hi ∧ AcceptedAt A H c.rounds c.model ∧ Prior A c.rounds c.lower := by
  rw [bisect]
  by_cases D : lo<hi
  · simp only [dif_pos D]
    let mid := lo+(hi-lo)/2
    have W : lo≤mid := by dsimp [mid]; omega
    have V : mid<hi := by dsimp [mid]; omega
    have W1 : mid-lo<hi-lo := by omega
    have W2 : hi-(mid+1)<hi-lo := by omega
    change (let c := (match solveNamed (withBudget A mid) H with
      | .inl M => let R := bisect A H lo mid M lower; (R.1,R.2+1)
      | .inr N => let R := bisect A H (mid+1) hi upper N; (R.1,R.2+1)).1
      lo≤c.rounds ∧ c.rounds≤hi ∧ AcceptedAt A H c.rounds c.model ∧ Prior A c.rounds c.lower)
    have Z := solveNamed_valid (withBudget A mid) H
    cases E : solveNamed (withBudget A mid) H with
    | inl M =>
      rw [E] at Z
      have J : AcceptedAt A H mid M := Z
      obtain ⟨A1,A2,A3,A4⟩ := bisect_valid A H lo mid M lower W J L
      exact ⟨A1,A2.trans V.le,A3,A4⟩
    | inr ps =>
      rw [E] at Z
      have J : checkNoBurnBox A mid ps=true := by
        change checkNoBurnBox (withBudget A mid) mid ps=true at Z
        rwa [checkNoBurnBox_reset] at Z
      have K : Prior A (mid+1) ps := Or.inr (by simpa using J)
      obtain ⟨A1,A2,A3,A4⟩ := bisect_valid A H (mid+1) hi upper ps (by omega) U K
      have W : lo≤(bisect A H (mid+1) hi upper ps).1.rounds := by omega
      exact ⟨W,A2,A3,A4⟩
  · have E : lo=hi := by omega
    subst lo
    simp [U,L]
termination_by hi-lo

/-- For width strictly below 2^b, at most b calls to the decision oracle
    are charged by the bisection, not counting the initial upper witness. -/
theorem bisect_probes_bound (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : List Proof) (b : ℕ) (B : hi-lo<2^b) :
    (bisect A H lo hi upper lower).2≤b := by
  induction b generalizing lo hi upper lower with
  | zero =>
    have E : ¬lo<hi := by simp at B; omega
    rw [bisect,dif_neg E]
  | succ b ih =>
    rw [bisect]
    by_cases D : lo<hi
    · simp only [dif_pos D]
      let mid := lo+(hi-lo)/2
      have U : mid-lo<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      have L : hi-(mid+1)<2^b := by rw [Nat.pow_succ] at B; dsimp [mid]; omega
      change (match solveNamed (withBudget A mid) H with
        | .inl M => let R := bisect A H lo mid M lower; (R.1,R.2+1)
        | .inr N => let R := bisect A H (mid+1) hi upper N; (R.1,R.2+1)).2≤b+1
      cases E : solveNamed (withBudget A mid) H with
      | inl M => exact Nat.add_le_add_right (ih lo mid M lower U) 1
      | inr N => exact Nat.add_le_add_right (ih (mid+1) hi upper N L) 1
    · rw [dif_neg D]
      exact Nat.zero_le _

theorem bisect_log_bound (A : RawInput) (H : 0<A.names.size) (lo hi : ℕ)
    (upper : ModelCert) (lower : List Proof) :
    (bisect A H lo hi upper lower).2≤Nat.clog 2 (hi-lo+1) :=
  bisect_probes_bound A H lo hi upper lower _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))

def optimizeCompactFast (A : RawInput) : Except String CompactOptimalData :=
  if H : 0<A.names.size then
    match solveNamed (withBudget A A.names.size) H with
    | .inl M => candidateCompact A H (bisect A H 0 A.names.size M []).1
    | .inr _ => .error "known feasible upper bound refused"
  else .ok ⟨0,none,[]⟩

theorem optimizeCompactFast_certified (A : RawInput) :
    ∃ D W, optimizeCompactFast A=.ok D ∧ checkCompactOptimal A D=.ok W ∧
      D.rounds=A.burningNumber := by
  by_cases H : 0<A.names.size
  · have S := solveNamed_valid (withBudget A A.names.size) H
    cases E : solveNamed (withBudget A A.names.size) H with
    | inr ps =>
      rw [E] at S
      change checkNoBurnBox (withBudget A A.names.size) A.names.size ps=true at S
      rw [checkNoBurnBox_reset] at S
      exact False.elim (checkNoBurnBox_sound A _ _ S (burns_card A))
    | inl M =>
      rw [E] at S
      have U : AcceptedAt A H A.names.size M := S
      obtain ⟨_,B,V,L⟩ := bisect_valid A H 0 A.names.size M [] (Nat.zero_le _) U (Or.inl rfl)
      obtain ⟨D,W,R,T,_⟩ := candidateCompact_checked A H _ B L V
      exact ⟨D,W,by simp [optimizeCompactFast,H,E,R],T,W.number⟩
  · let D : CompactOptimalData := ⟨0,none,[]⟩
    have V : ∃ W, checkCompactOptimal A D=.ok W := by simp [checkCompactOptimal,H,D]
    obtain ⟨W,E⟩ := V
    exact ⟨D,W,by simp [optimizeCompactFast,H,D],E,W.number⟩

theorem optimizeCompactFast_nonNull (A : RawInput) {D : CompactOptimalData}
    (E : optimizeCompactFast A=.ok D) : D.positive≠some Json.null := by
  unfold optimizeCompactFast at E
  split at E
  · split at E
    · exact candidateCompact_nonNull _ _ _ E
    · contradiction
  · obtain rfl := Except.ok.inj E
    simp

def optimizeCompactFastJson (A : RawInput) : Except String Json :=
  (optimizeCompactFast A).map writeCompactOptimal

theorem optimizeCompactFastJson_certified (A : RawInput) :
    ∃ (j : Json) (w : Sigma (CompactOptimalChecked A)),
      optimizeCompactFastJson A=.ok j ∧ verifyCompactOptimalJson A j=.ok w ∧
      w.1=A.burningNumber := by
  obtain ⟨D,W,E,V,K⟩ := optimizeCompactFast_certified A
  refine ⟨writeCompactOptimal D,⟨D.rounds,W⟩,?_,?_,K⟩
  · rw [optimizeCompactFastJson,E]
    rfl
  · have S := readCompactOptimal_write D (optimizeCompactFast_nonNull A E)
    simp [verifyCompactOptimalJson,S,V,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms bisect_valid
#print axioms bisect_log_bound
#print axioms optimizeCompactFastJson_certified
end BurningVerified.Named
