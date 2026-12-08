import CapacitySlots

namespace BurningVerified.CapacityList
open Corridors

abbrev RawGroups := List (List ℤ)

def wire {m} : Option (Fin m) → ℤ
  | none => -1
  | some r => r.val

def domain (m : ℕ) (x : ℤ) : Prop := x = -1 ∨ 0 ≤ x ∧ x < (m : ℤ)

def decode (m : ℕ) (x : ℤ) : Option (Fin m) :=
  if h : 0 ≤ x ∧ x < (m : ℤ) then some ⟨x.toNat,by omega⟩ else none

theorem wire_valid {m : ℕ} (x : Option (Fin m)) : domain m (wire x) := by
  cases x with
  | none => exact Or.inl rfl
  | some r =>
    have h := r.isLt
    apply Or.inr
    change 0 ≤ (r.val:ℤ) ∧ (r.val:ℤ) < (m:ℤ)
    omega

theorem decode_wire_valid {m : ℕ} {x : ℤ} (h : domain m x) : wire (decode m x) = x := by
  rcases h with rfl | h
  · simp [decode,wire]
  · rw [decode,dif_pos h]
    change (x.toNat:ℤ)=x
    omega

theorem wire_eq_iff {m} (a b : Option (Fin m)) : wire a = wire b ↔ a=b := by
  cases a <;> cases b <;> simp [wire,Fin.ext_iff]

def wireCharge (x : ℤ) : ℤ := if x=-1 then 0 else 2*x+1

theorem charge_wire {m} (a : Option (Fin m)) :
    wireCharge (wire a) = ((slotValue a : ℕ) : ℤ) := by
  cases a with
  | none => simp [wireCharge,wire,slotValue]
  | some r => simp [wireCharge,wire,slotValue,capacity]

def wireTotal (xs : List ℤ) : ℤ := (xs.map wireCharge).sum

theorem wire_total {m} (xs : Slots m) :
    wireTotal (xs.map wire) = ((charges (active xs) : ℕ) : ℤ) := by
  rw [optional_sum]
  simp [wireTotal,List.map_map,Function.comp_def,charge_wire]

def wireGroups {m} (xss : SlotGroups m) : RawGroups := xss.map (List.map wire)

theorem wire_flatten {m} (xss : SlotGroups m) :
    (wireGroups xss).flatten = xss.flatten.map wire := by
  induction xss with
  | nil => rfl
  | cons a xs ih => simp [wireGroups] at ih ⊢

inductive RawChecks (m : ℕ) : List ℕ → List ℕ → RawGroups → Prop
  | nil (ds : List ℕ) : RawChecks m ds [] []
  | cons {d cap : ℕ} {ds caps : List ℕ} {xs : List ℤ} {rest : RawGroups}
    (size : xs.length=cap) (valid : ∀ x∈xs, domain m x)
    (enough : (d:ℤ) ≤ wireTotal xs)
    (later : RawChecks m ds caps rest) : RawChecks m (d::ds) (cap::caps) (xs::rest)

theorem raw_checks_iff {m} (ds caps : List ℕ) (xss : SlotGroups m) :
    RawChecks m ds caps (wireGroups xss) ↔ SlotChecks ds caps xss := by
  induction xss generalizing ds caps with
  | nil =>
    constructor
    · intro c
      cases c
      exact .nil _
    · intro c
      cases c
      exact .nil _
  | cons xs rest ih =>
    constructor
    · intro c
      cases c with
      | cons size valid enough later =>
        exact .cons (by simpa using size) (by rwa [wire_total,Int.ofNat_le] at enough)
          ((ih _ _).mp later)
    · intro C
      cases C with
      | cons size enough later =>
        refine .cons (by simpa using size) ?_ (by rw [wire_total]; exact_mod_cast enough)
          ((ih _ _).mpr later)
        intro x hx
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
        exact wire_valid r

theorem raw_checks_domain {m ds caps xs}
    (C : RawChecks m ds caps xs) (a : ℤ) (ha : a ∈ xs.flatten) : domain m a := by
  induction C with
  | nil => simp at ha
  | cons size valid enough later ih =>
    rcases List.mem_append.mp ha with ha | ha
    · exact valid a ha
    · exact ih ha

theorem wire_groups_decode {m : ℕ} (xs : RawGroups)
    (valid : ∀ a ∈ xs.flatten, domain m a) :
    wireGroups (xs.map (List.map (decode m))) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold wireGroups at ih ⊢
    simp only [List.map_cons]
    have A : List.map wire (List.map (decode m) x) = x := by
      rw [List.map_map]
      calc
        _ = List.map id x := List.map_congr_left (fun a ha => decode_wire_valid (valid a (List.mem_append_left _ ha)))
        _ = x := List.map_id x
    rw [A,ih (fun a ha => valid a (List.mem_append_right _ ha))]

def noRealRepeat (a b : ℤ) : Prop := a=-1 ∨ b=-1 ∨ a≠b

def RawGlobal {m} (S : RSet m) (xss : RawGroups) : Prop :=
  xss.flatten.Pairwise noRealRepeat ∧ ∀ x ∈ xss.flatten, ∀ r∈S, x ≠ (r.val:ℤ)

theorem active_mem {m} (xs : Slots m) (r : Fin m) :
    r ∈ active xs ↔ some r ∈ xs := by
  simp [active,List.mem_filterMap]

theorem wire_unequal_iff {m} (a b : Option (Fin m)) :
    noRealRepeat (wire a) (wire b) ↔ ∀ r, a=some r → b≠some r := by
  cases a <;> cases b <;> simp [noRealRepeat,wire,Fin.ext_iff]
  rename_i a b
  constructor
  · intro H r ea eb
    exact H (ea.trans eb.symm)
  · intro H e
    exact H a rfl e.symm

theorem wire_nodup_iff {m} (xs : Slots m) :
    (active xs).Nodup ↔ (xs.map wire).Pairwise noRealRepeat := by
  induction xs with
  | nil => simp [active]
  | cons x xs ih =>
    rw [List.map_cons,List.pairwise_cons,← ih]
    cases x with
    | none =>
      change (active xs).Nodup ↔ _
      simp [noRealRepeat,wire]
    | some r =>
      change (r::active xs).Nodup ↔ _
      rw [List.nodup_cons]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨?_,b⟩
        intro y hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        apply (wire_unequal_iff _ _).mpr
        intro t e f
        have rt : r=t := Option.some.inj e
        subst t
        exact a ((active_mem xs r).mpr (f ▸ hz))
      · rintro ⟨a,b⟩
        refine ⟨?_,b⟩
        intro R
        have H := (wire_unequal_iff (some r) (some r)).mp
          (a _ (List.mem_map.mpr ⟨some r,(active_mem xs r).mp R,rfl⟩))
        exact H r rfl rfl

theorem raw_global_iff {m} (S : RSet m) (xss : SlotGroups m) :
    RawGlobal S (wireGroups xss) ↔ Global S xss := by
  unfold RawGlobal Global activeAll
  rw [wire_flatten,← wire_nodup_iff]
  refine and_congr_right ?_
  intro _
  constructor
  · intro H r hr rs
    have A := H (wire (some r)) (List.mem_map.mpr ⟨some r,(active_mem _ _).mp hr,rfl⟩) r rs
    exact A rfl
  · intro H x hx r rs eq
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
    have p : y=some r := (wire_eq_iff y (some r)).mp (ey.trans eq)
    exact H r ((active_mem _ _).mpr (p ▸ hy)) rs

/-- Exact integer-slot reformulation with range disjunctions, valid
    disequalities, and a single linear-sum capacity check at the tail. -/
theorem integer_slots_iff {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let caps := (verifiedPolicy (ds.length-1)).schedule S.card es
    Fit S ds ↔ ∃ xss : RawGroups, RawChecks m es caps xss ∧ RawGlobal S xss ∧
      ((es.drop caps.length).sum:ℤ) + (mass S:ℤ) + wireTotal xss.flatten ≤ m^2 := by
  constructor
  · intro H
    obtain ⟨xss,slots,D,I⟩ := (optional_slots_iff S ds).mp H
    refine ⟨wireGroups xss,(raw_checks_iff _ _ _).mpr slots,(raw_global_iff S xss).mpr D,?_⟩
    rw [wire_flatten,wire_total]
    exact_mod_cast I
  · rintro ⟨xss,R,G,I⟩
    let zs := xss.map (List.map (decode m))
    have E : wireGroups zs = xss := wire_groups_decode xss (raw_checks_domain R)
    rw [← E] at R G I
    have a := (raw_checks_iff _ _ _).mp R
    have b := (raw_global_iff S _).mp G
    rw [wire_flatten,wire_total] at I
    exact (optional_slots_iff S ds).mpr ⟨zs,a,b,by exact_mod_cast I⟩

theorem wire_disequality_split (x y : ℤ) :
    noRealRepeat x y ↔ x=-1 ∨ y=-1 ∨ x+1≤y ∨ y+1≤x := by
  unfold noRealRepeat
  omega

#print axioms raw_checks_iff
#print axioms raw_global_iff
#print axioms integer_slots_iff
end BurningVerified.CapacityList
