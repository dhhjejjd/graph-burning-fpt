import ReserveRequests
import BinaryRefill
import Mathlib.Tactic.Ring

namespace BurningReserve
open BurningOrdinary BurningRefill

def repeatSteps (steps : List ℕ) : ℕ → List ℕ
  | 0 => []
  | b+1 => steps ++ repeatSteps steps b

theorem cost_append (a b : List ℕ) : cost (a++b) = cost a + cost b := by
  simp [cost]

theorem cost_repeat (steps : List ℕ) (b : ℕ) :
    cost (repeatSteps steps b) = b * cost steps := by
  induction b with
  | zero => simp [repeatSteps,cost]
  | succ b ih => simp [repeatSteps,cost_append,ih,Nat.succ_mul,Nat.add_comm]

theorem repeatSteps_mem (steps : List ℕ) (b x : ℕ)
    (h : x ∈ repeatSteps steps b) : x ∈ steps := by
  induction b with
  | zero => simp [repeatSteps] at h
  | succ b ih =>
    rw [repeatSteps.eq_2,List.mem_append] at h
    exact h.elim id ih

theorem binarySteps_properties (n : ℕ) :
    cost (binarySteps n) = 2*n ∧ ∀ x ∈ binarySteps n, 0 < x ∧ 2*x ≤ 2^n := by
  induction n with
  | zero => simp [cost,binarySteps]
  | succ n ih =>
    have hpos : 0 < 2^n := Nat.two_pow_pos _
    constructor
    · simp [binarySteps,cost,slots] at *
      have J := ih.1
      omega
    · intro x hx
      rw [binarySteps.eq_2,List.mem_cons] at hx
      rw [Nat.pow_succ]
      rcases hx with rfl | hx
      · exact ⟨hpos,by omega⟩
      · obtain ⟨h,le⟩ := ih.2 x hx
        exact ⟨h,by omega⟩

def makePairs (anchors ds : List ℕ) : List (ℕ×ℕ) :=
  anchors.zipWith (fun a d => (a,a+d)) ds

theorem makePairs_spec (anchors ds : List ℕ)
    (len : anchors.length = ds.length) (pos : ∀ d ∈ ds, 0 < d) :
    differences (makePairs anchors ds) = ds ∧
    (∀ z ∈ makePairs anchors ds, z.1 ≤ z.2) ∧
    endpoints (makePairs anchors ds) = labels anchors ds := by
  induction ds generalizing anchors with
  | nil => cases anchors <;> simp_all [differences,makePairs,endpoints,labels]
  | cons d ds ih =>
    cases anchors with
    | nil => simp at len
    | cons a as =>
      have hlen : as.length = ds.length := by simpa using len
      obtain ⟨A,B,C⟩ := ih as hlen (fun d hd => pos d (by simp [hd]))
      have hp := pos d (by simp)
      refine ⟨by simp [makePairs,differences] at *; exact A, ?_,?_⟩
      · intro z hz
        change z ∈ (a,a+d)::makePairs as ds at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · dsimp; omega
        · exact B z hz
      · change a::(a+d)::endpoints (makePairs as ds) = block a d ++ labels as ds
        rw [C]
        simp [block,Nat.ne_of_gt hp]

theorem zip_append {α β γ : Type*} (f : α → β → γ) (x a : List α) (y b : List β)
    (hlen : x.length = y.length) :
    (x++a).zipWith f (y++b) = x.zipWith f y ++ a.zipWith f b := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons z x ih =>
    cases y with
    | nil => simp at hlen
    | cons w y =>
      simp only [List.length_cons] at hlen
      simpa using ih y (by omega)

theorem labels_append {x a y b : List ℕ} (h : x.length = y.length) :
    labels (x++a) (y++b) = labels x y ++ labels a b := by
  rw [labels,zip_append _ _ _ _ _ h,List.flatten_append]
  rfl

theorem split_anchors (anchors a b : List ℕ) (len : anchors.length = (a++b).length) :
    ∃ x y, anchors = x++y ∧ x.length = a.length ∧ y.length = b.length := by
  refine ⟨anchors.take a.length,anchors.drop a.length, (List.take_append_drop _ _).symm, ?_,?_⟩
  · simp [List.length_take,len]
  · simp [List.length_drop,len]

theorem decode_blocks (n b : ℕ) (anchors : List ℕ)
    (len : anchors.length = (repeatSteps (binarySteps n) b).length) :
    ∃ blocks : List (List (ℕ×ℕ)),
      blocks.length = b ∧
      (∀ p ∈ blocks, differences p = binarySteps n ∧ ∀ z ∈ p, z.1 ≤ z.2) ∧
      endpoints blocks.flatten = labels anchors (repeatSteps (binarySteps n) b) := by
  induction b generalizing anchors with
  | zero =>
    have h : anchors = [] := by simpa [repeatSteps,List.length_eq_zero_iff] using len
    subst anchors
    exact ⟨[],rfl,by simp,rfl⟩
  | succ b ih =>
    obtain ⟨a,z,rfl,ha,hz⟩ := split_anchors anchors (binarySteps n)
      (repeatSteps (binarySteps n) b) len
    obtain ⟨first,ord,E⟩ := makePairs_spec a (binarySteps n) ha
      (fun x hx => ((binarySteps_properties n).2 x hx).1)
    obtain ⟨tail,lt,ok,S⟩ := ih z hz
    refine ⟨makePairs a (binarySteps n) :: tail,by simp [lt],?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨first,ord⟩
      · exact ok p hp
    · rw [repeatSteps.eq_2,labels_append ha]
      change endpoints (makePairs a (binarySteps n) ++ tail.flatten) = _
      unfold endpoints at E S ⊢
      rw [List.flatMap_append,E,S]

structure Gadget where
  single : ℕ
  blocks : List (List (ℕ×ℕ))

def items (g : Gadget) : List ℕ := g.single :: endpoints g.blocks.flatten

def WellFormed (n : ℕ) (g : Gadget) : Prop :=
  g.blocks.length = 12 ∧
  ∀ p ∈ g.blocks, differences p = binarySteps n ∧ ∀ z ∈ p, z.1 ≤ z.2

def gadgetSteps (n : ℕ) : List ℕ := 0 :: repeatSteps (binarySteps n) 12

theorem decode_gadgets (n k : ℕ) (anchors : List ℕ)
    (len : anchors.length = (repeatSteps (gadgetSteps n) k).length) :
    ∃ gs : List Gadget, gs.length = k ∧
      (∀ g ∈ gs, WellFormed n g) ∧ gs.flatMap items = labels anchors (repeatSteps (gadgetSteps n) k) := by
  induction k generalizing anchors with
  | zero =>
    have h : anchors = [] := by simpa [repeatSteps,List.length_eq_zero_iff] using len
    subst anchors
    exact ⟨[],rfl,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨a,z,rfl,ha,hz⟩ := split_anchors anchors (gadgetSteps n)
      (repeatSteps (gadgetSteps n) k) len
    cases a with
    | nil => simp [gadgetSteps] at ha
    | cons u a =>
      have len' : a.length = (repeatSteps (binarySteps n) 12).length := by
        simpa [gadgetSteps] using ha
      obtain ⟨blocks,l,w,e⟩ := decode_blocks n 12 a len'
      obtain ⟨gs,ll,ww,ee⟩ := ih z hz
      refine ⟨⟨u,blocks⟩::gs,by simp [ll],?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨l,w⟩
        · exact ww g hg
      · rw [repeatSteps.eq_2, labels_append ha]
        change (u::endpoints blocks.flatten) ++ gs.flatMap items =
          (u::labels a (repeatSteps (binarySteps n) 12)) ++
             labels z (repeatSteps (gadgetSteps n) k)
        rw [e,ee]

/-- Constructs all twelve-block gadgets at once, together with the global
    no-overlap and no-hole conditions. -/
theorem gadgets_exist (H : Finset ℕ) (n K k : ℕ)
    (power : K = 2*2^n)
    (room : 2*(H.card+k*(24*n+1)) < K/4) :
    ∃ gs : List Gadget,
      gs.length = k ∧ (∀ g ∈ gs, WellFormed n g) ∧
      (gs.flatMap items).Nodup ∧
      (∀ a ∈ gs.flatMap items, a < K/2 ∧ a ∉ H) := by
  let ds := repeatSteps (gadgetSteps n) k
  have b : ∀ x ∈ ds, x ≤ K/4 := by
    intro x hx
    have P := repeatSteps_mem (gadgetSteps n) k x hx
    change x ∈ 0::repeatSteps (binarySteps n) 12 at P
    rcases List.mem_cons.mp P with rfl | P
    · omega
    · have h := (binarySteps_properties n).2 x (repeatSteps_mem _ _ _ P)
      omega
  have c : cost ds = k*(24*n+1) := by
    dsimp [ds]
    rw [cost_repeat]
    change k*(slots 0+cost (repeatSteps (binarySteps n) 12)) = _
    rw [cost_repeat,(binarySteps_properties n).1]
    simp only [slots,if_true]
    ring
  obtain ⟨anchors,len,_,nd,membership,_⟩ := reserve_requests (K/2) (K/4) H ds b
    (by rw [c]; omega)
  obtain ⟨gs,lg,w,e⟩ := decode_gadgets n k anchors len
  exact ⟨gs,lg,w,by rw [e]; exact nd,by rw [e]; exact membership⟩

#print axioms gadgets_exist
end BurningReserve
