import MirrorArithmetic
import Mathlib.Data.Finset.Card

namespace BurningReserve

def slots (d : ℕ) : ℕ := if d = 0 then 1 else 2

def cost (ds : List ℕ) : ℕ := (ds.map slots).sum

/-- A zero request occupies one label, not two copies of the same label. -/
def block (a d : ℕ) : List ℕ := if d = 0 then [a] else [a,a+d]

@[simp] theorem length_block (a d : ℕ) : (block a d).length = slots d := by
  by_cases h : d = 0 <;> simp [block,slots,h]

theorem block_nodup (a d : ℕ) : (block a d).Nodup := by
  by_cases h : d = 0
  · simp [block,h]
  · simp [block,h]

theorem block_cases {a d x} (h : x ∈ block a d) : x = a ∨ x = a+d := by
  by_cases hd : d = 0 <;> simpa [block,hd] using h

def labels (anchors ds : List ℕ) : List ℕ :=
  (anchors.zipWith block ds).flatten

/-- The inequality is checked for the supplied total request budget. The
    conclusion simultaneously proves freshness across all requests. -/
theorem reserve_requests (N D : ℕ) (used : Finset ℕ) (ds : List ℕ)
    (bounded : ∀ d ∈ ds, d ≤ D)
    (room : 2*(used.card + cost ds) < N-D) :
    ∃ anchors : List ℕ,
      anchors.length = ds.length ∧
      (anchors.zipWith (fun a d => a+d) ds).all (· < N) = true ∧
      (labels anchors ds).Nodup ∧
      (∀ a ∈ labels anchors ds, a < N ∧ a ∉ used) ∧
      (labels anchors ds).length = cost ds := by
  induction ds generalizing used with
  | nil => exact ⟨[],rfl,rfl,by simp [labels],by simp [labels],rfl⟩
  | cons d ds ih =>
    have bd := bounded d (by simp)
    have enough : 2*used.card < N-d := by omega
    obtain ⟨a,ha,hfree,hfree'⟩ := BurningMirror.pairAvailable N d used enough
    let more := used ∪ (block a d).toFinset
    have count : more.card ≤ used.card + slots d := by
      calc
        more.card ≤ used.card + (block a d).toFinset.card := Finset.card_union_le _ _
        _ ≤ used.card + slots d := by
          have h := List.toFinset_card_le (block a d)
          rw [length_block] at h
          omega
    have step : 2*(more.card + cost ds) < N-D := by
      change 2*(used.card + (slots d + cost ds)) < N-D at room
      omega
    obtain ⟨later,len,okN,nd,valid,conserve⟩ := ih more
      (fun x hx => bounded x (by simp [hx])) step
    refine ⟨a::later,by simp [len],?_,?_,?_,?_⟩
    · have H : a+d < N := by omega
      simpa [H] using okN
    · rw [show labels (a::later) (d::ds) = block a d ++ labels later ds from rfl]
      rw [List.nodup_append]
      refine ⟨block_nodup a d,nd,?_⟩
      intro x hx y hy ne
      subst y; exact (valid x hy).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    · intro x hx
      change x ∈ block a d ++ labels later ds at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases block_cases hx with rfl | rfl
        · exact ⟨by omega,hfree⟩
        · exact ⟨by omega,hfree'⟩
      · exact ⟨(valid x hx).1, fun M => (valid x hx).2 (Finset.mem_union_left _ M)⟩
    · change (block a d ++ labels later ds).length = slots d + cost ds
      simp [conserve]

#print axioms reserve_requests
end BurningReserve
