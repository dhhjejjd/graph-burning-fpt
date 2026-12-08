import OddStreams
import Mathlib.Data.List.Perm.Basic

namespace BurningRefill
open BurningOrdinary

def endpoints (ps : List (ℕ × ℕ)) : List ℕ := ps.flatMap (fun z => [z.1,z.2])

def baseline (ps : List (ℕ × ℕ)) : ℕ := mass odd (ps.map Prod.fst)

def differences (ps : List (ℕ × ℕ)) : List ℕ := ps.map (fun z => z.2-z.1)

/-- Every value in [0,C] is realized by handing each group exactly one
    endpoint of every pair; no piece is copied or thrown away. -/
def CanRefill (ps : List (ℕ × ℕ)) (C : ℕ) : Prop :=
  ∀ x ≤ C, ∃ left right,
    (left ++ right).Perm (endpoints ps) ∧ mass odd left = baseline ps + 2*x

theorem refill_nil : CanRefill [] 0 := by
  intro t ht
  refine ⟨[],[],List.Perm.nil,?_⟩
  simp [baseline]
  omega

theorem place_ends (a b : ℕ) (left right : List ℕ) :
    (a::left ++ b::right).Perm (a::b::(left++right)) := by
  exact List.Perm.cons _ (List.perm_middle)

theorem refill_cons {ps : List (ℕ × ℕ)} {A a b : ℕ}
    (ready : CanRefill ps A) (ordered : a ≤ b) (join : b-a ≤ A+1) :
    CanRefill ((a,b)::ps) (A+(b-a)) := by
  intro t ht
  by_cases h : t ≤ A
  · obtain ⟨left,right,perm,bal⟩ := ready t h
    refine ⟨a::left,b::right,(place_ends a b left right).trans
      (List.Perm.cons _ (List.Perm.cons _ perm)),?_⟩
    simp [baseline,bal,Nat.add_assoc]
  · obtain ⟨left,right,perm,bal⟩ := ready (t-(b-a)) (by omega)
    have e := ((place_ends b a left right).trans
      (List.Perm.swap a b (left++right))).trans (List.Perm.cons _ (List.Perm.cons _ perm))
    refine ⟨b::left,a::right,e,?_⟩
    simp [baseline,bal,odd]
    omega

theorem refill_append {A B : ℕ} {xs ys : List (ℕ×ℕ)}
    (X : CanRefill xs A) (Y : CanRefill ys B) : CanRefill (xs++ys) (A+B) := by
  intro t ht
  let u := min t A
  let v := t-u
  have vu : u+v=t := by dsimp [u,v]; omega
  obtain ⟨left,right,p,bl⟩ := X u (by dsimp [u]; omega)
  obtain ⟨l,r,q,br⟩ := Y v (by dsimp [u,v]; omega)
  refine ⟨left++l,right++r, ?_,?_⟩
  · have e : (l++right).Perm (right++l) := List.perm_append_comm
    have h := ((e.append_right r).append_left left)
    have p' := p.append q
    simp only [endpoints,List.flatMap_append] at p' ⊢
    simp only [List.append_assoc] at h p' ⊢
    exact h.trans p'
  · simp [baseline,bl,br]
    omega

/-- Powers of two with largest gap first, orientation irrelevant across
    blocks but each individual pair is given in increasing order. -/
def binarySteps : ℕ → List ℕ
  | 0 => []
  | n+1 => 2^n :: binarySteps n

theorem refill_binary (n : ℕ) (ps : List (ℕ×ℕ))
    (shape : differences ps = binarySteps n)
    (good : ∀ z ∈ ps, z.1 ≤ z.2) : CanRefill ps (2^n-1) := by
  induction n generalizing ps with
  | zero =>
    cases ps with
    | nil => exact refill_nil
    | cons z tl => simp [differences,binarySteps] at shape
  | succ n ih =>
    cases ps with
    | nil => simp [differences,binarySteps] at shape
    | cons z tl =>
      rcases z with ⟨a,b⟩
      simp only [differences,List.map_cons,binarySteps,List.cons.injEq] at shape
      obtain ⟨step,tail⟩ := shape
      have h := ih tl tail (fun z hz => good z (by simp [hz]))
      have P : 0 < 2^n := Nat.two_pow_pos _
      have E : 2^(n+1)-1 = (2^n-1)+(b-a) := by rw [Nat.pow_succ]; omega
      rw [E]
      exact refill_cons h (good (a,b) (by simp)) (by omega)

theorem refill_blocks (n : ℕ) (blocks : List (List (ℕ×ℕ)))
    (wellFormed : ∀ p ∈ blocks, differences p = binarySteps n ∧ ∀ z ∈ p, z.1 ≤ z.2) :
    CanRefill blocks.flatten (blocks.length * (2^n-1)) := by
  induction blocks with
  | nil => simpa using refill_nil
  | cons p tail ih =>
    have hp := wellFormed p (by simp)
    have ht := ih (fun p hin => wellFormed p (by simp [hin]))
    have R := refill_append (refill_binary n p hp.1 hp.2) ht
    simpa only [List.flatten_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using R

/-- An odd singleton repairs parity, while the even part is realized by
    complete binary blocks. The final two lists retain all actual items. -/
theorem refill_singleton {ps : List (ℕ×ℕ)} {n z x : ℕ}
    (ready : CanRefill ps n) (hx : x ≤ 2*n) (hz : odd z ≤ x) :
    ∃ left right,
      (left++right).Perm (z::endpoints ps) ∧ mass odd left = baseline ps+x := by
  by_cases h : x%2=0
  · obtain ⟨l,r,p,bal⟩ := ready (x/2) (by omega)
    refine ⟨l,z::r,(List.perm_middle).trans (List.Perm.cons _ p),?_⟩
    omega
  · obtain ⟨l,r,p,bal⟩ := ready ((x-odd z)/2) (by omega)
    refine ⟨z::l,r,List.Perm.cons _ p,?_⟩
    simp only [mass_cons]
    have M : odd z % 2 = 1 := by unfold odd; omega
    omega

/-- Numerical constants of the Round 6 refill. -/
theorem refill_round6 (n K z x : ℕ) (blocks : List (List (ℕ×ℕ)))
    (wellFormed : ∀ p ∈ blocks, differences p = binarySteps n ∧ ∀ z ∈ p, z.1 ≤ z.2)
    (twelve : blocks.length = 12) (power : K = 2 * 2^n) (large : 16 ≤ K)
    (low : odd z < K) (lower : 3*K ≤ x) (upper : x ≤ 7*K) :
    ∃ l r, (l++r).Perm (z::endpoints blocks.flatten) ∧
      mass odd l = baseline blocks.flatten + x := by
  have R := refill_blocks n blocks wellFormed
  exact refill_singleton R (by rw [twelve]; omega) (by omega)

#print axioms refill_binary
#print axioms refill_round6
end BurningRefill
