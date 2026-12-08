import ReducedEstimates
set_option maxHeartbeats 2100000
namespace BurningVerified.Symbolic.Refute.ReducedScan

def coordinates (r : ℕ) : List ℤ :=
  (List.range (2*r+1)).map (fun i : ℕ => (i:ℤ)-(r:ℤ))

theorem coordinate_mem (r : ℕ) (z : ℤ) (Z : |z|≤(r:ℤ)) : z∈coordinates r := by
  obtain ⟨L,U⟩ := abs_le.mp Z
  let i := (z+(r:ℤ)).toNat
  have E : (i:ℤ)=z+(r:ℤ) := Int.toNat_of_nonneg (by omega)
  have I : i < 2*r+1 := by omega
  unfold coordinates
  have F : (i:ℤ)-(r:ℤ)=z := by omega
  exact (List.mem_map (f:=fun j : ℕ => (j:ℤ)-(r:ℤ))).mpr ⟨i,List.mem_range.mpr I,F⟩

abbrev Triple := ℤ × ℤ × ℤ
abbrev Pair := ℤ × ℤ

def grid3 : List Triple :=
  (coordinates 17).flatMap (fun a=>(coordinates 13).flatMap (fun b=>(coordinates 11).map (fun c=>(a,b,c))))

def grid2 : List Pair :=
  (coordinates 6).flatMap (fun a=>(coordinates 5).map (fun b=>(a,b)))

theorem grid3_mem (a b c : ℤ) (A : |a|≤17) (B : |b|≤13) (C : |c|≤11) : (a,b,c)∈grid3 :=
  List.mem_flatMap.mpr ⟨a,coordinate_mem 17 a A,List.mem_flatMap.mpr ⟨b,coordinate_mem 13 b B,
    List.mem_map.mpr ⟨c,coordinate_mem 11 c C,rfl⟩⟩⟩

theorem grid2_mem (a b : ℤ) (A : |a|≤6) (B : |b|≤5) : (a,b)∈grid2 :=
  List.mem_flatMap.mpr ⟨a,coordinate_mem 6 a A,List.mem_map.mpr ⟨b,coordinate_mem 5 b B,rfl⟩⟩

theorem flat_size {α β : Type} (xs : List α) (f : α→List β) (n : ℕ)
    (H : ∀ x∈xs,(f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih (fun x X=>H x (by simp [X])),
      H a (by simp),Nat.succ_mul,Nat.add_comm]

theorem grid3_size : grid3.length=21735 := by
  unfold grid3
  rw [flat_size _ _ (27*23)]
  · simp [coordinates]
  · intro a _
    rw [flat_size _ _ 23]
    · simp [coordinates]
    · intro b _
      simp [coordinates]

theorem grid2_size : grid2.length=143 := by
  unfold grid2
  rw [flat_size _ _ 11]
  · simp [coordinates]
  · intro a _
    simp [coordinates]

def minIn {α : Type} (cost : α→ℚ) (xs : List α) (start : α) : α :=
  xs.foldl (fun a b=>if cost a≤cost b then a else b) start

theorem minIn_min {α : Type} (cost : α→ℚ) (xs : List α) (start : α) :
    cost (minIn cost xs start)≤cost start ∧
    ∀ a∈xs,cost (minIn cost xs start)≤cost a := by
  induction xs generalizing start with
  | nil => simp [minIn]
  | cons x xs ih =>
    by_cases H : cost start≤cost x
    · rw [show minIn cost (x::xs) start=minIn cost xs start by simp [minIn,H]]
      obtain ⟨A,B⟩ := ih start
      exact ⟨A,fun z Z=> (List.mem_cons.mp Z).elim (fun E=>E ▸ A.trans H) (B z)⟩
    · rw [show minIn cost (x::xs) start=minIn cost xs x by simp [minIn,H]]
      obtain ⟨A,B⟩ := ih x
      exact ⟨A.trans (le_of_not_ge H),fun z Z=> (List.mem_cons.mp Z).elim (fun E=>E ▸ A) (B z)⟩

theorem minIn_preserves {α : Type} (cost : α→ℚ) (xs : List α) (start : α)
    (P : α→Prop) (S : P start) (X : ∀ x∈xs,P x) : P (minIn cost xs start) := by
  induction xs generalizing start with
  | nil => exact S
  | cons x xs ih =>
    by_cases H : cost start≤cost x
    · simpa [minIn,H] using ih start S (fun z Z=>X z (by simp [Z]))
    · simpa [minIn,H] using ih x (X x (by simp)) (fun z Z=>X z (by simp [Z]))

def pick3 (w : Triple→ℚ) : Triple :=
  minIn w (grid3.filter (fun a=>decide (a≠(0,0,0)))) (1,0,0)

def pick2 (w : Pair→ℚ) : Pair :=
  minIn w (grid2.filter (fun a=>decide (a≠(0,0)))) (1,0)

theorem pick3_exact (m : Metric3) (M : m.Reduced) (w : Triple→ℚ)
    (Nonneg : ∀ z,0≤w z)
    (Inner : ∀ z,m.energy z.1 z.2.1 z.2.2≤3*(w z)^2)
    (Outer : (w (1,0,0))^2≤12*m.g₁) :
    pick3 w≠(0,0,0) ∧ ∀ z,z≠(0,0,0) → w (pick3 w)≤w z := by
  let xs := grid3.filter (fun a=>decide (a≠(0,0,0)))
  refine ⟨minIn_preserves w xs _ (fun a=>a≠(0,0,0)) (by decide)
    (fun a A=>of_decide_eq_true (List.mem_filter.mp A).2),?_⟩
  intro z Z
  have H := minIn_min w xs (1,0,0)
  by_cases D : w z<w (1,0,0)
  · obtain ⟨A,B,C⟩ := m.improvement_scan M z.1 z.2.1 z.2.2 (w z) (w (1,0,0))
      (Nonneg z) D (Inner z) Outer
    exact H.2 z (List.mem_filter.mpr ⟨grid3_mem _ _ _ A B C,decide_eq_true Z⟩)
  · exact H.1.trans (le_of_not_gt D)

theorem pick2_exact (m : Metric2) (M : m.Reduced) (w : Pair→ℚ)
    (Nonneg : ∀ z,0≤w z) (Inner : ∀ z,m.energy z.1 z.2≤2*(w z)^2)
    (Outer : (w (1,0))^2≤8*m.g₁) :
    pick2 w≠(0,0) ∧ ∀ z,z≠(0,0) → w (pick2 w)≤w z := by
  let xs := grid2.filter (fun a=>decide (a≠(0,0)))
  refine ⟨minIn_preserves w xs _ (fun a=>a≠(0,0)) (by decide)
    (fun a A=>of_decide_eq_true (List.mem_filter.mp A).2),?_⟩
  intro z Z
  have H := minIn_min w xs (1,0)
  by_cases D : w z<w (1,0)
  · obtain ⟨A,B⟩ := m.improvement_scan M z.1 z.2 (w z) (w (1,0))
      (Nonneg z) D (Inner z) Outer
    exact H.2 z (List.mem_filter.mpr ⟨grid2_mem _ _ A B,decide_eq_true Z⟩)
  · exact H.1.trans (le_of_not_gt D)

#print axioms pick3_exact
#print axioms pick2_exact
end BurningVerified.Symbolic.Refute.ReducedScan
