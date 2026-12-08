import FractionalVolume

namespace BurningVerified.Volume
open scoped BigOperators

/-- Exact obstruction for three rounds: after the two large balls,
    precisely one radius-zero ball remains. -/
theorem three_iff_pair {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b) :
    (∃ t≤3, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) ↔
    ∃ c d, (Finset.univ \ (ballSet edge c 2 ∪ ballSet edge d 1)).card≤1 := by
  let : Nonempty (Fin n) := ⟨z⟩
  constructor
  · rintro ⟨t,T,h,L,B⟩
    obtain ⟨p,P⟩ := cover_of_legal z T L B
    refine ⟨p 0,p 1,?_⟩
    apply (Finset.card_le_card (t := {p 2}) ?_).trans (by simp)
    intro v V
    have O := (Finset.mem_sdiff.mp V).2
    obtain ⟨i,I,R⟩ := P v
    have H : v∈ballSet edge (p i) (3-i-1) := (ballSet_exact edge HE ..).mpr R
    have S : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases S with rfl|rfl|rfl
    · exact (O (Finset.mem_union_left _ H)).elim
    · exact (O (Finset.mem_union_right _ H)).elim
    · exact H
  · rintro ⟨c,d,H⟩
    obtain ⟨a,A⟩ := Finset.card_le_one_iff_subset_singleton.mp H
    let p (i : ℕ) := if i=0 then c else if i=1 then d else a
    apply legal_of_cover (m := 3) p
    intro v
    by_cases C : v∈ballSet edge c 2
    · exact ⟨0,by decide,(ballSet_exact edge HE ..).mp (by simpa [p] using C)⟩
    by_cases D : v∈ballSet edge d 1
    · exact ⟨1,by decide,(ballSet_exact edge HE ..).mp (by simpa [p] using D)⟩
    have M : v ∈ ({a} : Finset (Fin n)) := A (by simp [C,D])
    exact ⟨2,by decide,(ballSet_exact edge HE ..).mp M⟩

/-- Retain the actual overlap of the largest two balls, then apply the
    volume bound only to the residual and the smaller radii. -/
theorem pair_residual_bound {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b)
    (T : Finset (Fin n)) (k : ℕ)
    (P : ∃ t≤k+2, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) :
    ∃ c d, let U := T \ (ballSet edge c (k+1) ∪ ballSet edge d k)
           U.card ≤ (profile edge U k).sum := by
  obtain ⟨t,H,h,L,B⟩ := P
  obtain ⟨p,C⟩ := cover_of_legal z H L B
  let U := T \ (ballSet edge (p 0) (k+1) ∪ ballSet edge (p 1) k)
  refine ⟨p 0,p 1,?_⟩
  let box (r : ℕ) := U∩ballSet edge (p (k+2-r-1)) r
  have HT : U ⊆ (Finset.range k).biUnion box := by
    intro v V
    have N := (Finset.mem_sdiff.mp V).2
    obtain ⟨i,I,R⟩ := C v
    have M := (ballSet_exact edge HE ..).mpr R
    have J : 2 ≤ i := by
      by_contra! F
      have H : i=0 ∨ i=1 := by omega
      rcases H with rfl|rfl
      · exact N (Finset.mem_union_left _ (by
          have X : k+2-0-1=k+1 := by omega
          rwa [X] at M))
      · exact N (Finset.mem_union_right _ (by
          have X : k+2-1-1=k := by omega
          rwa [X] at M))
    let r := k+2-i-1
    have Q : r<k := by omega
    have X : k+2-r-1=i := by omega
    refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr Q,?_⟩
    change v∈U∩ballSet edge (p (k+2-r-1)) r
    rw [X]
    exact Finset.mem_inter.mpr ⟨V,M⟩
  calc
    U.card ≤ ((Finset.range k).biUnion box).card := Finset.card_le_card HT
    _ ≤ ∑ i ∈ Finset.range k,(box i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range k,capacity edge U i :=
      Finset.sum_le_sum (fun i _ => capacity_bound edge U _ _)
    _ = (profile edge U k).sum := by
      rw [profile_exact,sum_list_range]

#print axioms pair_residual_bound

/-- Fractional certificates can be supplied by uniform center choices:
    the column counts, not row regularity alone, are the condition needed. -/
theorem fractional_uniform {n : ℕ} (edge : Fin n → Fin n → Bool) (hn : 0<n) (k : ℕ)
    (H : ∀ v, n ≤ ∑ r : Fin k,
      (Finset.univ.filter fun c => v∈ballSet edge c r.val).card) :
    FractionalBallCover edge k := by
  have N : (0 : ℚ)<n := Nat.cast_pos.mpr hn
  refine ⟨fun _ _ => 1/(n:ℚ),fun _ _ => div_nonneg zero_le_one N.le,fun r => ?_,fun v => ?_⟩
  · simp [Nat.ne_of_gt hn]
  · simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,
      ← Nat.cast_sum]
    rw [mul_one_div]
    exact (le_div_iff₀ N).mpr (by simpa using (show
      (n : ℚ) ≤ (↑(∑ r : Fin k, (Finset.univ.filter fun c =>
        v∈ballSet edge c r.val).card) : ℚ) from by exact_mod_cast H v))

/-- A legal integral schedule is feasible in the rational relaxation. -/
theorem legal_gives_fractional {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b) (k : ℕ)
    (W : ∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v) :
    FractionalBallCover edge k := by
  obtain ⟨t,T,h,L,B⟩ := W
  obtain ⟨p,P⟩ := cover_of_legal z T L B
  let center (r : Fin k) := p (k-r.val-1)
  let x (r : Fin k) (c : Fin n) : ℚ := if center r=c then 1 else 0
  have X (r : Fin k) (c : Fin n) : 0≤x r c := by
    by_cases K : center r=c <;> simp [x,K]
  refine ⟨x,X,fun r => by simp [x],?_⟩
  intro v
  obtain ⟨i,I,R⟩ := P v
  let r : Fin k := ⟨k-i-1,by omega⟩
  have C : center r=p i := by dsimp [center,r]; congr 1; omega
  have H : v∈ballSet edge (center r) r.val := by
    rw [C]
    exact (ballSet_exact edge HE ..).mpr R
  have term_nneg (s : Fin k) (c : Fin n) :
      0≤(if v∈ballSet edge c s.val then x s c else 0) := by
    by_cases V : v∈ballSet edge c s.val
    · simpa only [V,if_true] using X s c
    · simp [V]
  calc
    (1 : ℚ) = (if v∈ballSet edge (center r) r.val then x r (center r) else 0) := by simp [H,x]
    _ ≤ ∑ c,if v∈ballSet edge c r.val then x r c else 0 :=
      Finset.single_le_sum (fun c _ => term_nneg r c) (Finset.mem_univ _)
    _ ≤ ∑ s,∑ c,if v∈ballSet edge c s.val then x s c else 0 :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg (fun c _ => term_nneg s c)) (Finset.mem_univ _)

#print axioms legal_gives_fractional

theorem not_fractional_zero {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n) :
    ¬FractionalBallCover edge 0 := by
  rintro ⟨x,_,_,H⟩
  exact (not_le.mpr (zero_lt_one : (0:ℚ)<1)) (by simpa using H z)

theorem fractional_one_gives_legal {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b)
    (F : FractionalBallCover edge 1) :
    ∃ t≤1, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  obtain ⟨x,HX,Budget,Cover⟩ := F
  have bound := fractional_weight_bound (fun (r : Fin 1) c => ballSet edge c r.val) x
    (fun _ => (1:ℚ)) (fun _ => (1:ℚ)) HX (fun _ => zero_le_one)
    Budget Cover (fun r c => by
      have R : r.val=0 := by have X := r.isLt; omega
      simp [R,ballSet])
  have hn : n≤1 := by exact_mod_cast (by simpa using bound : (n:ℚ)≤1)
  apply legal_of_cover (m := 1) (fun _ => z)
  intro v
  have H : v=z := by
    apply Fin.ext
    have V := v.isLt
    have Z := z.isLt
    omega
  exact ⟨0,by decide,(ballSet_exact edge HE ..).mp (by simp [ballSet,H])⟩

#print axioms not_fractional_zero
#print axioms fractional_one_gives_legal

/-- No integrality gap can occur in two rounds. With the alert from
    unit weights, one largest radius-one ball leaves at most one vertex. -/
theorem fractional_two_gives_legal {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b)
    (F : FractionalBallCover edge 2) :
    ∃ t≤2, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  let : Nonempty (Fin n) := ⟨z⟩
  by_contra NotLegal
  have miss (c : Fin n) : 1 < (Finset.univ \ ballSet edge c 1).card := by
    by_contra! C
    obtain ⟨a,A⟩ := Finset.card_le_one_iff_subset_singleton.mp C
    let p (i : ℕ) := if i=0 then c else a
    apply NotLegal
    apply legal_of_cover (m := 2) p
    intro v
    by_cases H : v∈ballSet edge c 1
    · exact ⟨0,by decide,(ballSet_exact edge HE ..).mp (by simpa [p] using H)⟩
    · have M : v ∈ ({a} : Finset (Fin n)) := A (by simp [H])
      exact ⟨1,by decide,(ballSet_exact edge HE ..).mp M⟩
  have mass (c : Fin n) :
      (Finset.univ \ ballSet edge c 1).card + (ballSet edge c 1).card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hn : 2≤n := by have X := miss z; have Y := mass z; omega
  let cap (r : Fin 2) : ℕ := if r.val=0 then 1 else n-2
  have capBound (r : Fin 2) (c : Fin n) : (ballSet edge c r.val).card≤cap r := by
    have R : r.val=0 ∨ r.val=1 := by have X := r.isLt; omega
    rcases R with R|R
    · simp only [cap,R,if_true,ballSet,Finset.card_singleton,le_refl]
    · have X := miss c
      have Y := mass c
      simp only [cap,R,one_ne_zero,if_false]
      omega
  obtain ⟨x,HX,Budget,Cover⟩ := F
  have bound := fractional_weight_bound (fun (r : Fin 2) c => ballSet edge c r.val) x
    (fun _ => (1:ℚ)) (fun r => (cap r:ℚ)) HX (fun _ => zero_le_one)
    Budget Cover (fun r c => by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast capBound r c)
  have Z : (∑ r : Fin 2,cap r) = 1+(n-2) := by
    change (∑ r : Fin 2,if r.val=0 then 1 else n-2) = _
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if r=0 then 1 else n-2) 2]
    simp [Finset.sum_range_succ]
  have BoundNat : n≤∑ r : Fin 2,cap r := by
    exact_mod_cast (by simpa [← Nat.cast_sum] using bound : (n:ℚ) ≤ ↑(∑ r : Fin 2,cap r))
  rw [Z] at BoundNat
  omega

#print axioms fractional_two_gives_legal

theorem fractional_small_iff_legal {n : ℕ} (edge : Fin n → Fin n → Bool) (z : Fin n)
    {E : Fin n → Fin n → Prop} (HE : ∀ a b, edge a b=true ↔ E a b)
    (k : ℕ) (K : k≤2) :
    FractionalBallCover edge k ↔ ∃ t≤k, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  refine ⟨?_,legal_gives_fractional edge z HE k⟩
  have S : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases S with rfl|rfl|rfl
  · exact fun H => ((not_fractional_zero edge z) H).elim
  · exact fractional_one_gives_legal edge z HE
  · exact fractional_two_gives_legal edge z HE

#print axioms fractional_small_iff_legal

namespace Heawood
/-- Points 0..6, lines 7..13; line j contains j,j+1,j+3 mod 7. -/
def edge (a b : Fin 14) : Bool :=
  let incident (p l : ℕ) := [(l-7)%7,(l-7+1)%7,(l-7+3)%7].contains p
  if a.val<7 then if b.val<7 then false else incident a.val b.val
  else if b.val<7 then incident b.val a.val else false

def E (a b : Fin 14) : Prop := edge a b=true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem column_total (v : Fin 14) :
    ∑ r : Fin 3, (Finset.univ.filter fun c => v∈ballSet edge c r.val).card = 15 := by
  revert v
  decide

/- Only small incidence identities are computed here; the equivalence
    to legal sequential burning is the generic theorem above. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem two_ball_bound (c d : Fin 14) :
    2 ≤ (Finset.univ \ (ballSet edge c 2 ∪ ballSet edge d 1)).card := by
  revert c d
  decide

theorem fractional_three : FractionalBallCover edge 3 := by
  apply fractional_uniform edge (by decide)
  intro v
  rw [column_total v]
  decide

theorem all_weights_pass (w : Fin 14 → ℕ) :
    weightMass w Finset.univ ≤ (weightedProfile edge w 3).sum := by
  by_contra! F
  exact weighted_rejects_fractional edge w 3 F fractional_three

set_option maxRecDepth 30000 in
theorem not_fractional_two : ¬FractionalBallCover edge 2 := by
  exact weighted_rejects_fractional edge (fun _ => 1) 2 (by decide)

theorem not_three : ¬∃ t≤3, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  intro H
  obtain ⟨c,d,U⟩ := (three_iff_pair edge 0 (fun _ _ => Iff.rfl)).mp H
  have V := two_ball_bound c d
  exact (by omega : False)

theorem four_suffices : ∃ t≤4, ∃ h, Legal E t h ∧ ∀ v, Burned E t h v := by
  apply legal_of_cover (fun _ => (0 : Fin 14))
  intro v
  refine ⟨0,by decide,(ballSet_exact edge (fun _ _ => Iff.rfl) ..).mp ?_⟩
  have H : ballSet edge 0 3 = Finset.univ := by decide
  change v∈ballSet edge 0 3
  rw [H]
  simp

#print axioms three_iff_pair
#print axioms fractional_uniform
#print axioms fractional_three
#print axioms all_weights_pass
#print axioms not_fractional_two
#print axioms not_three
#print axioms four_suffices
end Heawood
end BurningVerified.Volume
