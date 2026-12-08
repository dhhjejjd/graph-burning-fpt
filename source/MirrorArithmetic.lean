import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace BurningMirror

def wt (x : ℕ) : ℤ := 2*(x : ℤ)+1

def mirror (K r : ℕ) : ℕ := K-1-r

theorem mirrorTotal (K r : ℕ) (hr : r<K) :
    wt r + wt (mirror K r) = 2*(K : ℤ) := by
  unfold wt mirror
  omega

/-- The fixed pair baseline is independent of which indices are picked. -/
theorem crossSwap (K a b : ℕ) (ha : a<K) (hb : b<K) :
    wt b + wt (mirror K a) = 2*(K : ℤ) + 2*((b : ℤ)-a) ∧
    wt a + wt (mirror K b) = 2*(K : ℤ) - 2*((b : ℤ)-a) := by
  unfold wt mirror
  constructor <;> omega

theorem cut_correction (D C before after : ℤ) :
    D - C + after - before + (C + before - after) = D := by omega

/-- Translate the blocked labels backwards to overcount the forbidden starts. -/
theorem pairAvailable (N d : ℕ) (used : Finset ℕ) (small : 2*used.card < N-d) :
    ∃ a < N-d, a ∉ used ∧ a+d ∉ used := by
  classical
  let bad := used ∪ used.image (fun a => a-d)
  have card : bad.card ≤ 2*used.card := by
    calc
      bad.card ≤ used.card + (used.image (fun a => a-d)).card :=
        Finset.card_union_le _ _
      _ ≤ 2*used.card := by
        have h := Finset.card_image_le (s:=used) (f:=fun a => a-d)
        omega
  have existence : ∃ a ∈ Finset.range (N-d), a ∉ bad := by
    by_contra! notEx
    have V := Finset.card_le_card notEx
    rw [Finset.card_range] at V
    omega
  obtain ⟨a,hr,hb⟩ := existence
  refine ⟨a,Finset.mem_range.mp hr,?_ ,?_⟩
  · intro h
    exact hb (Finset.mem_union_left _ h)
  · intro h
    apply hb
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨a+d,h,Nat.add_sub_cancel a d⟩

theorem fivePieces (n k : ℕ) (H : n ≤ 5*k) :
    ∃ a b c d e : ℕ,
      a≤k ∧ b≤k ∧ c≤k ∧ d≤k ∧ e≤k ∧ n=a+b+c+d+e := by
  let a := min n k
  let b := min (n-a) k
  let c := min (n-a-b) k
  let d := min (n-a-b-c) k
  let e := n-a-b-c-d
  refine ⟨a,b,c,d,e, ?_⟩
  dsimp [a,b,c,d,e]
  omega

#print axioms mirrorTotal
#print axioms crossSwap
#print axioms pairAvailable
#print axioms fivePieces
end BurningMirror
