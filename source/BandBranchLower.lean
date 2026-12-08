import BandBounds

namespace BurningVerified.CapacityList
open BurningPartition
open scoped BigOperators

def hardWindow (p Q : ℕ) : Finset ℕ :=
  Finset.Ico ((2^findExponent p Q / 2)^2) ((2^findExponent p Q)^2)

theorem chosen_pow_bounds (p Q : ℕ) :
    3 ≤ findExponent p Q ∧ 8 ≤ (2:ℕ)^findExponent p Q := by
  let n := findExponent p Q
  have A := (findExponent_valid p Q).1
  change 16 ≤ (2:ℕ)*2^n at A
  change 3 ≤ n ∧ 8 ≤ (2:ℕ)^n
  refine ⟨?_,by omega⟩
  by_contra! X
  have Z : (2:ℕ)^n ≤ 4 := (Nat.pow_le_pow_iff_right (by decide)).mpr (by omega : n≤2)
  omega

theorem hardWindow_count (p Q : ℕ) :
    (2:ℕ)^findExponent p Q ≤ (hardWindow p Q).card := by
  let n := findExponent p Q
  let x : ℕ := 2^n
  have ⟨N,X⟩ := chosen_pow_bounds p Q
  change 3 ≤ n at N
  change 8 ≤ x at X
  have Z : x=2*2^(n-1) := by
    dsimp [x]
    rw [← Nat.pow_succ',show (n-1).succ=n by omega]
  have E : x/2 = 2^(n-1) := by omega
  simp only [hardWindow,Nat.card_Ico]
  change x ≤ x^2-(x/2)^2
  rw [E,Z]
  have X' : 4 ≤ (2:ℕ)^(n-1) := by omega
  have J : (2*2^(n-1):ℕ)+(2^(n-1))^2 ≤ (2*2^(n-1))^2 := by nlinarith
  omega

theorem hardWindow_rise (p Q d : ℕ) (D : d∈hardWindow p Q) :
    findExponent p Q+2 ≤ findExponent p (Q+d.sqrt) := by
  let n := findExponent p Q
  let x : ℕ := 2^n
  let k := findExponent p (Q+d.sqrt)
  have ⟨N,_⟩ := chosen_pow_bounds p Q
  change 3 ≤ n at N
  have Z : x=2*2^(n-1) := by
    dsimp [x]
    rw [← Nat.pow_succ',show (n-1).succ=n by omega]
  have H : x/2 ≤ d.sqrt := by
    apply Nat.le_sqrt.mpr
    simpa [x,n,pow_two] using (Finset.mem_Ico.mp D).1
  have B := (findExponent_valid p (Q+d.sqrt)).2.2
  change 2*(Q+d.sqrt+p*(24*(k+1)+1))+2 < (2*2^k)/4 at B
  have A : 2*x < 2^k := by omega
  have I : k > n+1 := by
    by_contra! J
    have L : (2:ℕ)^k ≤ 2^(n+1) :=
      (Nat.pow_le_pow_iff_right (by decide)).mpr J
    rw [Nat.pow_succ'] at L
    change (2:ℕ)^k ≤ 2*x at L
    omega
  omega

theorem hardWindow_is_small (p Q d : ℕ) (D : d∈hardWindow p Q) :
    d < (2^findExponent p Q)^2 := (Finset.mem_Ico.mp D).2

def hardPrefixes (p : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | _,0 => {[]}
  | Q,t+1 => (hardWindow p Q).biUnion fun d =>
      (hardPrefixes p (Q+d.sqrt) t).map ⟨List.cons d,by intro a b E; exact (List.cons.inj E).2⟩

theorem hardPrefixes_count (p Q t : ℕ) :
    2^(t*findExponent p Q + t*(t-1)) ≤ (hardPrefixes p Q t).card := by
  classical
  induction t generalizing Q with
  | zero => simp [hardPrefixes]
  | succ t ih =>
    rw [hardPrefixes]
    have dis : (↑(hardWindow p Q) : Set ℕ).PairwiseDisjoint (fun d =>
        (hardPrefixes p (Q+d.sqrt) t).map ⟨List.cons d,by
          intro a b E; exact (List.cons.inj E).2⟩) := by
      intro a _ b _ N
      apply Finset.disjoint_left.mpr
      intro x X Y
      obtain ⟨aa,_,rfl⟩ := Finset.mem_map.mp X
      obtain ⟨bb,_,E⟩ := Finset.mem_map.mp Y
      exact N ((List.cons.inj E).1.symm)
    rw [Finset.card_biUnion dis]
    simp only [Finset.card_map]
    let n := findExponent p Q
    have B (d : ℕ) (D : d∈hardWindow p Q) :
        2^(t*(n+2)+t*(t-1)) ≤ (hardPrefixes p (Q+d.sqrt) t).card := by
      apply le_trans _ (ih _)
      apply (Nat.pow_le_pow_iff_right (by decide)).mpr
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hardWindow_rise p Q d D)) _
    have C := Finset.sum_le_sum B
    rw [Finset.sum_const,nsmul_eq_mul] at C
    have E : n+(t*(n+2)+t*(t-1)) = (t+1)*n+(t+1)*t := by
      cases t with
      | zero => simp
      | succ u => simp; ring
    calc
      _ = (2:ℕ)^n * 2^(t*(n+2)+t*(t-1)) := by rw [←Nat.pow_add,E,Nat.add_sub_cancel]
      _ ≤ (hardWindow p Q).card * 2^(t*(n+2)+t*(t-1)) :=
        Nat.mul_le_mul_right _ (hardWindow_count p Q)
      _ ≤ _ := C

theorem hardPrefix_succ {p Q t : ℕ} {xs : List ℕ}
    (A : xs ∈ hardPrefixes p Q (t+1)) :
    ∃ d∈hardWindow p Q, ∃ ys∈hardPrefixes p (Q+d.sqrt) t, xs=d::ys := by
  rw [hardPrefixes] at A
  obtain ⟨d,D,B⟩ := Finset.mem_biUnion.mp A
  obtain ⟨ys,Y,E⟩ := Finset.mem_map.mp B
  exact ⟨d,D,ys,Y,E.symm⟩

theorem hardPrefix_len {p Q t : ℕ} {xs : List ℕ} (A : xs∈hardPrefixes p Q t) :
    xs.length=t := by
  induction t generalizing xs Q with
  | zero => simp [hardPrefixes] at A; simp [A]
  | succ t ih =>
    obtain ⟨d,D,ys,Y,rfl⟩ := hardPrefix_succ A
    simp [ih Y]

theorem hardPrefix_actual {p Q t : ℕ} {xs : List ℕ} (A : xs∈hardPrefixes p Q t) (last : ℕ) :
    ∃ U, splitBands p Q (xs++[last]) = (xs,[last],U) := by
  induction t generalizing xs Q with
  | zero =>
    simp [hardPrefixes] at A
    subst xs
    exact ⟨Q,rfl⟩
  | succ t ih =>
    obtain ⟨d,D,ys,Y,rfl⟩ := hardPrefix_succ A
    obtain ⟨U,K⟩ := ih Y
    cases E : ys++[last] with
    | nil =>
      have F := congrArg List.length E
      simp at F
    | cons a as =>
      have J := hardWindow_is_small p Q d D
      refine ⟨U,?_⟩
      have K' : splitBands p (Q+d.sqrt) (a::as) = (ys,[last],U) := E ▸ K
      rw [List.cons_append,E,splitBands,if_pos J,K']

theorem hardPrefix_sorted {p Q t : ℕ} {xs : List ℕ} (A : xs∈hardPrefixes p Q t) :
    xs.Pairwise (·<·) ∧ ∀ d∈xs, (2^findExponent p Q / 2)^2 ≤ d := by
  induction t generalizing xs Q with
  | zero =>
    simp [hardPrefixes] at A
    simp [A]
  | succ t ih =>
    obtain ⟨d,D,ys,Y,rfl⟩ := hardPrefix_succ A
    obtain ⟨S,W⟩ := ih Y
    let n := findExponent p Q
    let k := findExponent p (Q+d.sqrt)
    have C : n+2≤k := hardWindow_rise p Q d D
    have P : 4*2^n ≤ (2:ℕ)^k := by
      have E := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mpr C
      rw [Nat.pow_add] at E
      omega
    have L : (2:ℕ)^n ≤ 2^k/2 := by omega
    have Z := Nat.pow_le_pow_left L 2
    have B : d < ((2:ℕ)^n)^2 := hardWindow_is_small p Q d D
    have F : (2^n/2)^2 ≤ d := (Finset.mem_Ico.mp D).1
    refine ⟨.cons (fun a H => B.trans_le (Z.trans (W a H))) S,?_⟩
    intro a H
    rcases List.mem_cons.mp H with rfl|H
    · exact F
    · exact (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans (Z.trans (W a H))

theorem hardPrefix_uniform {p Q t : ℕ} {xs : List ℕ}
    (A : xs ∈ hardPrefixes p Q t) (T : t ≤ p) :
    ∀ d∈xs, d < BurningVerified.Symbolic.smallLimit p Q (t+1) := by
  have N := hardPrefix_len A
  have S := (hardPrefix_sorted A).1.imp Nat.le_of_lt
  let last := xs.sum
  have P : (xs ++ [last]).Pairwise (·≤·) := by
    apply List.pairwise_append.mpr
    refine ⟨S,by simp,?_⟩
    intro x X y Y
    obtain rfl := List.mem_singleton.mp Y
    exact List.le_sum_of_mem X
  have L : (xs ++ [last]).length = t+1 := by simp [N]
  obtain ⟨U,E⟩ := hardPrefix_actual A last
  have H := splitBands_spec p Q (xs ++ [last]) P (by omega)
  rw [E] at H
  obtain ⟨_,_,_,F⟩ := H
  simpa only [BurningVerified.Symbolic.smallLimit,L] using F

theorem hardPrefix_quadratic (p Q : ℕ) :
    2^(p*(p-1)) ≤ (hardPrefixes p Q p).card := by
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mpr
    (Nat.le_add_left _ _)).trans (hardPrefixes_count p Q p)

#print axioms hardWindow_count
#print axioms hardWindow_rise
#print axioms hardPrefixes_count
#print axioms hardPrefix_actual
#print axioms hardPrefix_sorted
#print axioms hardPrefix_uniform
#print axioms hardPrefix_quadratic
end BurningVerified.CapacityList
