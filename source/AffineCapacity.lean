import IntegerCapacity

namespace BurningVerified.CapacityList

theorem Prefix.clip {m} {S T : RSet m} {es caps blocks}
    (F : Prefix S es caps blocks T) : Prefix S es (caps.map (min m)) blocks T := by
  induction F with
  | nil => exact .nil _ _
  | @cons S A T d c ds caps blocks avoid enough h rest ih =>
    have q : A.card≤m := by
      simpa using Finset.card_le_card (Finset.subset_univ A)
    exact .cons avoid enough (Nat.le_min.mpr ⟨q,h⟩) ih

theorem Prefix.unclip {m} {S T : RSet m} {es caps blocks}
    (F : Prefix S es (caps.map (min m)) blocks T) : Prefix S es caps blocks T := by
  induction caps generalizing S T es blocks with
  | nil =>
    cases F
    exact .nil _ _
  | cons cap caps ih =>
    cases F with
    | cons avoid enough small later =>
      exact .cons avoid enough (small.trans (Nat.min_le_right _ _)) (ih later)

def clipped {m} (S : RSet m) (ds : List ℕ) : List ℕ :=
  ((verifiedPolicy (ds.length-1)).schedule S.card (orderedDemands ds)).map (min m)

theorem clipped_bound {m} (S : RSet m) (ds : List ℕ) :
    (clipped S ds).sum ≤ (verifiedPolicy (ds.length-1)).slotBound S.card ds.length := by
  let l := (verifiedPolicy (ds.length-1)).schedule S.card (orderedDemands ds)
  have H : (l.map (min m)).sum ≤ l.sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have p : min m a ≤ a := Nat.min_le_right m a
      simp only [List.map_cons,List.sum_cons]
      omega
  have J := (verifiedPolicy (ds.length-1)).schedule_bound S.card (orderedDemands ds)
  rw [(orderedDemands_perm ds).length_eq] at J
  exact H.trans J

theorem clipped_prefix_iff {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let caps := clipped S ds
    Fit S ds ↔ ∃ bs T, Prefix S es caps bs T ∧
      (es.drop caps.length).sum + mass S + (bs.map mass).sum ≤ m^2 := by
  constructor
  · intro h
    obtain ⟨bs,T,F,W⟩ := (adaptive_capacity_iff S ds).mp h
    exact ⟨bs,T,F.clip,by simpa only [clipped,List.length_map] using W⟩
  · rintro ⟨bs,T,F,W⟩
    refine (adaptive_capacity_iff S ds).mpr ⟨bs,T,F.unclip,?_⟩
    simpa only [clipped,List.length_map] using W

/-- Each real or empty slot is represented by one integer radius and one
    integer charge, related by a disjunction of affine constraints. -/
def AffineRow (m : ℕ) (r : ℤ × ℤ) : Prop :=
  (r.1 = -1 ∧ r.2 = 0) ∨ (0 ≤ r.1 ∧ r.1+1 ≤ (m:ℤ) ∧ r.2 = 2*r.1+1)

theorem row_iff (m : ℕ) (r : ℤ × ℤ) :
    AffineRow m r ↔ domain m r.1 ∧ r.2 = wireCharge r.1 := by
  rcases r with ⟨x,w⟩
  by_cases H : x= -1 <;> simp [AffineRow,domain,wireCharge,H] <;> omega

abbrev AffineGroups := List (List (ℤ×ℤ))

def radii (xss : AffineGroups) : RawGroups := xss.map (List.map Prod.fst)

def charged (xss : AffineGroups) : ℤ := (xss.flatten.map Prod.snd).sum

def attachCharges (xss : RawGroups) : AffineGroups :=
  xss.map (List.map (fun x => (x,wireCharge x)))

inductive AffineChecks (m : ℕ) : List ℕ → List ℕ → AffineGroups → Prop
  | nil (ds) : AffineChecks m ds [] []
  | cons {d cap : ℕ} {ds caps : List ℕ} {xs : List (ℤ×ℤ)} {xss : AffineGroups}
      (count : xs.length=cap)
      (rows : ∀ r∈xs, AffineRow m r)
      (covers : (d:ℤ) ≤ (xs.map Prod.snd).sum)
      (rest : AffineChecks m ds caps xss) : AffineChecks m (d::ds) (cap::caps) (xs::xss)

theorem AffineChecks.flat_count {m} {es caps : List ℕ} {xs}
    (C : AffineChecks m es caps xs) : xs.flatten.length = caps.sum := by
  induction C <;> simp [*]

theorem attach_radii (xss : RawGroups) : radii (attachCharges xss) = xss := by
  induction xss <;> simp [radii,attachCharges,List.map_map,Function.comp_def, *]

theorem rows_sum {m} (xs : List (ℤ×ℤ)) (F : ∀ r∈xs, AffineRow m r) :
    (xs.map Prod.snd).sum = wireTotal (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    have e := ((row_iff m r).mp (F r (by simp))).2
    have a := ih (fun s h => F s (by simp [h]))
    simp only [wireTotal,List.map_cons,List.sum_cons] at a ⊢
    rw [e,a]

theorem affine_to_raw {m} {ds caps : List ℕ} {xss}
    (A : AffineChecks m ds caps xss) :
    RawChecks m ds caps (radii xss) ∧ charged xss = wireTotal (radii xss).flatten := by
  induction A with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons d cap ds caps xs xss count rows enough rest ih =>
    have piece := rows_sum xs rows
    refine ⟨.cons (by simpa using count) ?_ (by rwa [← piece]) ih.1,?_⟩
    · intro a ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact ((row_iff m r).mp (rows r hr)).1
    · simp only [wireTotal,charged,radii,List.map_cons,List.flatten_cons,List.map_append,List.sum_append]
      rw [piece]
      exact congrArg _ ih.2

theorem raw_to_affine {m} {ds caps : List ℕ} {xss}
    (R : RawChecks m ds caps xss) :
    AffineChecks m ds caps (attachCharges xss) := by
  induction R with
  | nil => exact .nil _
  | @cons d cap ds caps xs rest size valid cover later ih =>
    refine .cons (by simpa using size) ?_ ?_ ih
    · intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact (row_iff m _).mpr ⟨valid a ha,rfl⟩
    · simpa [wireTotal,List.map_map,Function.comp_def] using cover

theorem tail_integer_clip {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let caps := clipped S ds
    Fit S ds ↔ ∃ xss : RawGroups, RawChecks m es caps xss ∧ RawGlobal S xss ∧
      ((es.drop caps.length).sum:ℤ) + (mass S:ℤ) + wireTotal xss.flatten ≤ m^2 := by
  constructor
  · intro H
    obtain ⟨bs,T,F,B⟩ := (clipped_prefix_iff S ds).mp H
    obtain ⟨xss,K,G,M⟩ := slots_of_prefix F
    refine ⟨wireGroups xss,(raw_checks_iff _ _ _).mpr K,(raw_global_iff S xss).mpr G,?_⟩
    unfold activeAll at M
    rw [wire_flatten,wire_total,M]
    exact_mod_cast B
  · rintro ⟨xss,R,G,I⟩
    let zs := xss.map (List.map (decode m))
    have E : wireGroups zs = xss := wire_groups_decode xss (raw_checks_domain R)
    rw [← E] at R G I
    obtain ⟨bs,T,F,M⟩ := prefix_of_slots ((raw_checks_iff _ _ _).mp R) ((raw_global_iff S _).mp G)
    unfold activeAll at M
    rw [wire_flatten,wire_total,← M] at I
    exact (clipped_prefix_iff S ds).mpr ⟨bs,T,F,by exact_mod_cast I⟩

/-- Fixed numerical demands admit an exact disjunctive-affine certificate.
    Only the capped prefix uses variables; the remaining demands enter
    as a constant. Shape and slot budget depend on the static schedule. -/
theorem affine_capacity_iff {m} (S : RSet m) (ds : List ℕ) :
    let es := orderedDemands ds
    let caps := clipped S ds
    Fit S ds ↔ ∃ xss : AffineGroups, AffineChecks m es caps xss ∧
      RawGlobal S (radii xss) ∧
      ((es.drop caps.length).sum:ℤ) + (mass S:ℤ) + charged xss ≤ m^2 := by
  constructor
  · intro H
    obtain ⟨xs,R,G,T⟩ := (tail_integer_clip S ds).mp H
    have C := raw_to_affine R
    have E := (affine_to_raw C).2
    rw [attach_radii] at E
    exact ⟨attachCharges xs,C,by rwa [attach_radii],by rwa [E]⟩
  · rintro ⟨xss,C,G,T⟩
    obtain ⟨R,E⟩ := affine_to_raw C
    exact (tail_integer_clip S ds).mpr ⟨radii xss,R,G,by rwa [← E]⟩

theorem affine_slot_bound {m} (S : RSet m) (ds : List ℕ) {xss}
    (C : AffineChecks m (orderedDemands ds) (clipped S ds) xss) :
    xss.flatten.length ≤ (verifiedPolicy (ds.length-1)).slotBound S.card ds.length := by
  rw [C.flat_count]
  exact clipped_bound S ds

#print axioms clipped_prefix_iff
#print axioms affine_capacity_iff
#print axioms affine_slot_bound
end BurningVerified.CapacityList
