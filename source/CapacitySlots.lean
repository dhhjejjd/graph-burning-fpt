import AdaptiveCapacity

namespace BurningVerified.CapacityList
open Corridors
open scoped BigOperators

abbrev Slots (m : ℕ) := List (Option (Fin m))
abbrev SlotGroups (m : ℕ) := List (Slots m)

def active {m} (xs : Slots m) : List (Fin m) := xs.filterMap id

def activeAll {m} (xss : SlotGroups m) : List (Fin m) := active xss.flatten

def charges {m} (rs : List (Fin m)) : ℕ := (rs.map capacity).sum

@[simp] theorem charges_append {m} (a b : List (Fin m)) :
    charges (a++b) = charges a + charges b := by simp [charges]

@[simp] theorem active_cons_group {m} (A : Slots m) (xs : SlotGroups m) :
    activeAll (A::xs) = active A ++ activeAll xs := by simp [activeAll,active]

theorem charges_toFinset {m} (rs : List (Fin m)) (nd : rs.Nodup) :
    charges rs = mass rs.toFinset := by
  induction rs with
  | nil => simp [charges,mass]
  | cons a rs ih =>
    have h := List.nodup_cons.mp nd
    change capacity a + charges rs = mass (a::rs).toFinset
    rw [ih h.2,List.toFinset_cons]
    unfold mass
    rw [Finset.sum_insert]
    simpa using h.1

def slotValue {m} (x : Option (Fin m)) : ℕ := x.elim 0 capacity

theorem optional_sum {m} (xs : Slots m) :
    charges (active xs) = (xs.map slotValue).sum := by
  induction xs with
  | nil => simp [charges,active]
  | cons a xs ih => cases a <;> simp [charges,active,slotValue] at * <;> omega

inductive SlotChecks {m : ℕ} : List ℕ → List ℕ → SlotGroups m → Prop
  | nil (ds : List ℕ) : SlotChecks ds [] []
  | cons {d cap : ℕ} {ds caps : List ℕ} {xs : Slots m} {rest : SlotGroups m}
    (length : xs.length = cap) (enough : d ≤ charges (active xs))
    (tail : SlotChecks ds caps rest) : SlotChecks (d::ds) (cap::caps) (xs::rest)

theorem SlotChecks.flatten_count {m} {ds caps : List ℕ} {xss : SlotGroups m}
    (ok : SlotChecks ds caps xss) : xss.flatten.length = caps.sum := by
  induction ok <;> simp [*]

noncomputable def pad {m} (A : RSet m) (n : ℕ) : Slots m :=
  A.toList.map some ++ List.replicate (n-A.card) none

theorem pad_active {m} (A : RSet m) (n : ℕ) : active (pad A n) = A.toList := by
  simp [active,pad,List.filterMap_map]

theorem pad_count {m} (A : RSet m) (n : ℕ) (h : A.card≤n) :
    (pad A n).length = n := by
  simp [pad,Nat.add_sub_of_le h]

theorem pad_charges {m} (A : RSet m) (n : ℕ) : charges (active (pad A n)) = mass A := by
  rw [pad_active,charges_toFinset _ A.nodup_toList,Finset.toList_toFinset]

/-- Global distinctness ranges only over real radii. Empty slots may repeat. -/
def Global {m} (S : RSet m) (xss : SlotGroups m) : Prop :=
  (activeAll xss).Nodup ∧ ∀ r ∈ activeAll xss, r ∉ S

theorem slots_of_prefix {m} {S T : RSet m} {ds caps blocks}
    (cert : Prefix S ds caps blocks T) :
    ∃ xss, SlotChecks ds caps xss ∧ Global S xss ∧
      charges (activeAll xss) = (blocks.map mass).sum := by
  induction cert with
  | nil => exact ⟨[],SlotChecks.nil _,by simp [Global,activeAll,active],rfl⟩
  | @cons S A T d cap ds caps blocks avoid enough small cert ih =>
    obtain ⟨tail,tests,⟨nd,valid⟩,wt⟩ := ih
    let a := pad A cap
    have out : active a = A.toList := pad_active A cap
    have total : charges (active a) = mass A := pad_charges A cap
    have pads : (active a).Nodup := by rw [out]; exact A.nodup_toList
    refine ⟨a::tail,SlotChecks.cons (pad_count A cap small) (total.symm ▸ enough) tests,?_,?_⟩
    · unfold Global
      rw [active_cons_group,List.nodup_append]
      refine ⟨⟨pads,nd,?_⟩,?_⟩
      · intro r hr s hs eq
        subst s
        apply valid r hs
        rw [out,Finset.mem_toList] at hr
        exact Finset.mem_union_right _ hr
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · rw [out,Finset.mem_toList] at h
          exact (Finset.disjoint_left.mp avoid) h
        · exact fun H => valid r h (Finset.mem_union_left _ H)
    · simp only [active_cons_group,charges_append,total,wt,List.map_cons,List.sum_cons]

theorem prefix_of_slots {m} {S : RSet m} {ds caps : List ℕ} {xss : SlotGroups m}
    (test : SlotChecks ds caps xss) (good : Global S xss) :
    ∃ blocks T, Prefix S ds caps blocks T ∧ (blocks.map mass).sum = charges (activeAll xss) := by
  induction test generalizing S with
  | nil => exact ⟨[],S,Prefix.nil S _,rfl⟩
  | @cons d cap ds caps xs rest length enough test ih =>
    let A := (active xs).toFinset
    obtain ⟨nd,ex⟩ := good
    rw [active_cons_group,List.nodup_append] at nd
    have ownLen : A.card ≤ cap := by
      have aa := List.toFinset_card_le (active xs)
      have ab := List.length_filterMap_le (f:=id) (l:=xs)
      rw [length] at ab
      exact aa.trans ab
    have total : charges (active xs) = mass A := charges_toFinset _ nd.1
    have avoid : Disjoint A S := by
      apply Finset.disjoint_left.mpr
      intro r hr
      apply ex r
      rw [active_cons_group]
      exact List.mem_append_left _ (List.mem_toFinset.mp hr)
    have remains : Global (S∪A) rest := by
      refine ⟨nd.2.1,?_⟩
      intro r hr both
      rcases Finset.mem_union.mp both with h | h
      · exact ex r (by rw [active_cons_group]; exact List.mem_append_right _ hr) h
      · exact nd.2.2 r (List.mem_toFinset.mp h) r hr rfl
    obtain ⟨bs,T,H,M⟩ := ih remains
    refine ⟨A::bs,T,Prefix.cons avoid (total ▸ enough) ownLen H,?_⟩
    simp only [List.map_cons,List.sum_cons,M,active_cons_group,charges_append,total]

/-- A sized array of optional slots, with one scalar tail inequality,
    is an exact certificate for capacity feasibility. -/
theorem optional_slots_iff {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let P := verifiedPolicy (ds.length-1)
    let caps := P.schedule S.card es
    Fit S ds ↔ ∃ xss, SlotChecks es caps xss ∧ Global S xss ∧
      (es.drop caps.length).sum + mass S + charges (activeAll xss) ≤ m^2 := by
  constructor
  · intro F
    obtain ⟨bs,T,C,I⟩ := (adaptive_capacity_iff S ds).mp F
    obtain ⟨xss,K,G,M⟩ := slots_of_prefix C
    exact ⟨xss,K,G,by rwa [M]⟩
  · rintro ⟨xss,K,G,I⟩
    obtain ⟨bs,T,C,M⟩ := prefix_of_slots K G
    exact (adaptive_capacity_iff S ds).mpr ⟨bs,T,C,by rwa [M]⟩

#print axioms slots_of_prefix
#print axioms prefix_of_slots
#print axioms optional_slots_iff
end BurningVerified.CapacityList
