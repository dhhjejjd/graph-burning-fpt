import FastBandEnd

namespace BurningBand

/-- A reference compiler may use the actual maximum guessed demand, in
    place of the uniform polynomial ceiling. The fee is unchanged. -/
theorem solve_ceiling_irrel {s m q D E : ℕ} {H : Finset ℕ} {d : Profile s}
    (Q : H.card≤q) (A : ∀ i,d i≤D) (B : ∀ i,d i≤E) :
    solve m q D H d = solve m q E H d := by
  cases L : solve m q D H d with
  | some c =>
    exact ((solve_exact Q B c).mpr ((solve_exact Q A c).mp L)).symm
  | none =>
    cases R : solve m q E H d with
    | none => rfl
    | some c =>
      have X := (solve_exact Q A c).mpr ((solve_exact Q B c).mp R)
      rw [L] at X
      contradiction

#print axioms solve_ceiling_irrel
end BurningBand

namespace BurningVerified.CapacityList
open BurningBand

theorem solve_min_actual {m q : ℕ} (H : Finset ℕ) (Q : H.card≤q) (D : ℕ) (a : List ℕ) :
    solve m q (min D (a.max?.getD 0)) H (profileOf a) = solve m q D H (profileOf a) := by
  by_cases B : D ≤ a.max?.getD 0
  · simp [Nat.min_eq_left B]
  · have C := Nat.le_of_lt (Nat.lt_of_not_ge B)
    rw [Nat.min_eq_right C]
    have A : ∀ i, profileOf a i≤a.max?.getD 0 := fun i =>
      List.le_max?_getD_of_mem (List.getElem_mem i.isLt)
    exact solve_ceiling_irrel Q A (fun i => (A i).trans C)

def fixedFee {m} (S : RSet m) (D : ℕ) (small : List ℕ) (remaining : ℕ) : Bool :=
  match solve m S.card (min D (small.max?.getD 0)) (asNat S) (profileOf small) with
  | none => false
  | some fee => decide (fee+mass S+remaining ≤ m^2)

theorem fixedFee_exact {m} (S : RSet m) (D : ℕ) (small : List ℕ) (remaining : ℕ) :
    fixedFee S D small remaining = true ↔
      ∃ fee, solve m S.card D (asNat S) (profileOf small) = some fee ∧
        fee+mass S+remaining ≤ m^2 := by
  unfold fixedFee
  rw [solve_min_actual _ (by simp [asNat])]
  cases K : solve m S.card D (asNat S) (profileOf small) <;> simp

def fastFixed {m} (S : RSet m) (ds : List ℕ) : Bool :=
  let p := ds.length
  let q := S.card
  if m < tailLimit p q then
    ds.all (fun d => decide (d≤m^2)) && fixedFee S (m^2) ds 0
  else
    let a := ds.filter (fun d => decide (d<tinyLimit p q))
    let rest := ds.filter (fun d => decide (tinyLimit p q≤d))
    fixedFee S (tinyLimit p q) a rest.sum

theorem fastFixed_exact {m} (S : RSet m) (ds : List ℕ) :
    fastFixed S ds = true ↔ Fit S ds := by
  let p := ds.length
  let q := S.card
  by_cases H : m < tailLimit p q
  · have Z : (m < tailLimit ds.length S.card) := H
    simp only [fastFixed,if_pos Z,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    have cardinal (F : Fit S ds) (d : ℕ) (D : d∈ds) : d≤m^2 := by
      have W := F.budget
      unfold freeMass at W
      have K := List.le_sum_of_mem D
      omega
    have I (V : ∀ d∈ds, d≤m^2) : fixedFee S (m^2) ds 0 = true ↔ Fit S ds := by
      rw [fixedFee_exact]
      have K := fit_with_dp (n:=0) S (profileOf ds) (fun i : Fin 0 => Fin.elim0 i)
        le_rfl (fun i => V _ (List.getElem_mem i.isLt))
        (Q:=S.card+∑ i, (profileOf ds i).sqrt) le_rfl (Or.inl (by omega))
      rw [of_profileOf,List.ofFn_zero,List.append_nil] at K
      simpa using K.symm
    exact ⟨fun ⟨V,W⟩ => (I V).mp W,fun W => ⟨cardinal W,(I (cardinal W)).mpr W⟩⟩
  · have Z : ¬(m < tailLimit ds.length S.card) := H
    simp only [fastFixed,if_neg Z,fixedFee_exact]
    let test (d : ℕ) : Bool := decide (d<tinyLimit p q)
    let a := ds.filter test
    let rest := ds.filter (fun d => !test d)
    let b := rest.filter (fun d => decide (d<tailLimit p q))
    let t := rest.filter (fun d => !decide (d<tailLimit p q))
    have R : (fun d => decide (tinyLimit p q≤d)) = (fun d => !test d) := by
      funext d
      by_cases E : d < tinyLimit p q
      · simp [test,E,Nat.not_le_of_lt E]
      · simp [test,E,Nat.le_of_not_gt E]
    rw [R]
    change (∃ fee, solve m q (tinyLimit p q) (asNat S) (profileOf a) = some fee ∧
      fee+mass S+rest.sum≤m^2) ↔ Fit S ds
    have E : (b++t).Perm rest := List.filter_append_perm _ _
    have P : (a++b++t).Perm ds := by
      rw [List.append_assoc]
      exact ((List.Perm.refl a).append E).trans (List.filter_append_perm _ _)
    have A : ∀ i : Fin a.length, profileOf a i < tinyLimit p q := by
      intro i
      have M : profileOf a i ∈ a := List.getElem_mem i.isLt
      simpa [test] using (List.mem_filter.mp M).2
    have B : ∀ d∈b, tinyLimit p q≤d ∧ d<tailLimit p q := by
      intro d J
      have V := List.mem_filter.mp J
      exact ⟨by simpa [test] using (List.mem_filter.mp V.1).2,by simpa using V.2⟩
    have T : ∀ d∈t, tailLimit p q≤d := by
      intro d J
      simpa using (List.mem_filter.mp J).2
    have L : a.length+b.length+t.length ≤ p := by
      have K := P.length_eq
      simp only [List.length_append] at K
      omega
    have F := fit_three_band S (profileOf a) b t le_rfl L (Nat.le_of_not_gt H) A B T
    rw [of_profileOf] at F
    have PU : Fit S ds ↔ Fit S (a++b++t) := ⟨fun W => W.permute P.symm, fun W => W.permute P⟩
    rw [PU,F,← E.sum_eq,List.sum_append]
    simp only [q,Nat.add_assoc]

#print axioms fastFixed_exact
end BurningVerified.CapacityList

namespace BurningVerified.LeafBounds
open SimpleGraph Symbolic

theorem linear_width_fast_burning {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected) :
    ∃ h c, ∃ C : Corridors (Fin h) (Fin c), ∃ iso : C.Vertex ≃ V,
      0<h ∧ (∀ q≤h, Fintype.card (BandVar q C.longCount)≤63*maxLeaves G+3) ∧
      (∀ a b, C.Edge a b ↔ G.Adj (iso a) (iso b)) ∧
      ∀ m, (∃ t≤m, ∃ history, Legal G.Adj t history ∧ ∀ v, Burned G.Adj t history v) ↔
        FastBandAffineFeasible C m := by
  obtain ⟨h,c,C,iso,H,B,E,M⟩ := linear_width_burning G conn
  exact ⟨h,c,C,iso,H,B,E,fun _ => (M _).trans (fast_band_affine_iff C).symm⟩

#print axioms linear_width_fast_burning
end BurningVerified.LeafBounds
