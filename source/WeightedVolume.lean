import BallVolume

namespace BurningVerified.Volume

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def weightMass (w : α → ℕ) (S : Finset α) : ℕ :=
  ∑ v∈S,w v

theorem weightMass_mono (w : α → ℕ) {S T : Finset α} (H : S⊆T) :
    weightMass w S≤weightMass w T :=
  Finset.sum_le_sum_of_subset H

theorem weightMass_union_le (w : α → ℕ) (S T : Finset α) :
    weightMass w (S∪T)≤weightMass w S+weightMass w T := by
  have E : S∪T=(S\T)∪T := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [E,weightMass,Finset.sum_union Finset.sdiff_disjoint]
  exact Nat.add_le_add_right (weightMass_mono w Finset.sdiff_subset) _

theorem weightMass_biUnion_le (w : α → ℕ) (s : Finset β) (f : β→Finset α) :
    weightMass w (s.biUnion f)≤∑ i∈s,weightMass w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [weightMass]
  | @insert a s H ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert H]
    exact (weightMass_union_le w _ _).trans (Nat.add_le_add_left ih _)

variable {n : ℕ}

def weightedRow (w : Fin n → ℕ) (row : List (Finset (Fin n))) : ℕ :=
  (row.map (weightMass w)).foldr max 0

def weightedScan (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ) :
    ℕ → List (Finset (Fin n)) → List ℕ
  | 0,_ => []
  | k+1,row => weightedRow w row :: weightedScan edge w k (row.map (grow edge))

def weightedProfile (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ) (k : ℕ) : List ℕ :=
  weightedScan edge w k (fronts edge 0)

def weightedCapacity (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ) (r : ℕ) : ℕ :=
  weightedRow w (fronts edge r)

theorem weightedScan_exact (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ) (r k : ℕ) :
    weightedScan edge w k (fronts edge r)=(List.range' r k).map (weightedCapacity edge w) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [weightedScan,fronts_succ,ih,List.range'_succ,List.map_cons]; rfl

theorem weightedProfile_exact (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ) (k : ℕ) :
    weightedProfile edge w k=(List.range k).map (weightedCapacity edge w) := by
  rw [weightedProfile,weightedScan_exact,List.range_eq_range']

theorem weightedCapacity_bound (edge : Fin n → Fin n → Bool) (w : Fin n → ℕ)
    (r : ℕ) (v : Fin n) :
    weightMass w (ballSet edge v r)≤weightedCapacity edge w r := by
  apply max_mem
  apply List.mem_map.mpr
  exact ⟨ballSet edge v r,List.mem_map_of_mem (by simp),rfl⟩

theorem weightedVolume_bound {E : Fin n → Fin n → Prop}
    (edge : Fin n → Fin n → Bool) (HE : ∀ a b,edge a b=true ↔ E a b)
    (w : Fin n → ℕ) (k : ℕ)
    (P : ∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) :
    weightMass w Finset.univ≤(weightedProfile edge w k).sum := by
  by_cases N : 0<n
  · obtain ⟨t,H,h,L,B⟩ := P
    obtain ⟨plan,Plan⟩ := cover_of_legal ⟨0,N⟩ H L B
    let box (r : ℕ) := ballSet edge (plan (k-r-1)) r
    have Insert : Finset.univ ⊆ (Finset.range k).biUnion box := by
      intro v _
      obtain ⟨i,I,R⟩ := Plan v
      let r := k-i-1
      have J : r<k := by omega
      have X : k-r-1=i := by omega
      refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr J,?_⟩
      change v∈ballSet edge (plan (k-r-1)) r
      rw [X]
      exact (ballSet_exact edge HE ..).mpr R
    calc
      weightMass w Finset.univ ≤ weightMass w ((Finset.range k).biUnion box) := weightMass_mono w Insert
      _ ≤ ∑ i∈Finset.range k,weightMass w (box i) := weightMass_biUnion_le w _ _
      _ ≤ ∑ i∈Finset.range k,weightedCapacity edge w i :=
        Finset.sum_le_sum (fun i _ => weightedCapacity_bound edge w _ _)
      _ = (weightedProfile edge w k).sum := by rw [weightedProfile_exact,sum_list_range]
  · have H : n=0 := by omega
    subst n
    have Empty : (Finset.univ : Finset (Fin 0))=∅ := by ext x; exact Fin.elim0 x
    rw [Empty]
    simp [weightMass]

theorem weightedObstruction {E : Fin n → Fin n → Prop}
    (edge : Fin n → Fin n → Bool) (HE : ∀ a b,edge a b=true ↔ E a b)
    (w : Fin n → ℕ) (k : ℕ) (H : (weightedProfile edge w k).sum<weightMass w Finset.univ) :
    ¬∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v :=
  fun P => (not_le_of_gt H) (weightedVolume_bound edge HE w k P)

def targetWeight (T : Finset (Fin n)) (v : Fin n) : ℕ := if v∈T then 1 else 0

theorem weightMass_targetWeight (T S : Finset (Fin n)) :
    weightMass (targetWeight T) S=(T∩S).card := by
  unfold weightMass targetWeight
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter,Finset.inter_comm]

theorem weightedProfile_target (edge : Fin n → Fin n → Bool) (T : Finset (Fin n)) (k : ℕ) :
    weightedProfile edge (targetWeight T) k=profile edge T k := by
  rw [weightedProfile_exact,profile_exact]
  have E : weightMass (targetWeight T)=(fun S => (T∩S).card) := funext (weightMass_targetWeight T)
  simp [weightedCapacity,capacity,weightedRow,rowCap,E]

#print axioms weightedObstruction
#print axioms weightedProfile_target
end BurningVerified.Volume
