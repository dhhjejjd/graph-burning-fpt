import FastRunSize

namespace BurningVerified.FastRecovery
open BurningBand BurningOrdinary.Batch BurningVerified.CapacityList
open scoped BigOperators

theorem intervalCount_append (a b : List (List Run)) :
    intervalCount (a++b)=intervalCount a+intervalCount b := by
  simp [intervalCount]

/-- Quantitative recovered-output bound in terms of the verified hole
    budget and tail dimension. The statement concerns actual interval
    records, not the length of their expanded radius lists. -/
theorem staged_output_count {m p q D Q : ℕ} {H : Finset ℕ}
    {small mid tail : List ℕ} {rows : List (List Run)}
    (Hrange : ∀ r∈H,r<m) (C : H.card≤q) (top : ∀ d∈small,d≤D)
    (count : H.card+(small.map Nat.sqrt).sum+3*mid.length≤Q)
    (middle : ∀ d∈mid,16*(Q+1)≤d ∧ d<m)
    (ts : tail.length≤p)
    (OK : stagedRuns H m q D small mid tail=some rows) :
    let U := 8192*(p+Q+2)^2
    intervalCount rows≤Q+U+p*(Q+U/2+1+p*logCredit (m^2)) := by
  let d := profileOf small
  let E := min D (small.max?.getD 0)
  have Y : (witness m q E H d).bind (fun pr =>
      (middleRuns (prefixHoles H pr.2) mid).bind (fun mr =>
        (suffixRuns mr.1 m tail).map fun s => setRows pr.2++mr.2++s))=some rows := by
    unfold stagedRuns at OK
    change (do
      let (_,O) ← witness m q E H d
      let (T,B) ← middleRuns (prefixHoles H O) mid
      let R ← suffixRuns T m tail
      pure (setRows O++B++R)) = some rows at OK
    cases W : witness m q E H d with
    | none => simp [W,Bind.bind,Option.bind] at OK
    | some pr =>
      obtain ⟨f,P⟩ := pr
      rw [W] at OK
      dsimp only [Bind.bind,Option.bind] at OK ⊢
      cases X : middleRuns (prefixHoles H P) mid with
      | none => simp [X] at OK
      | some others =>
        obtain ⟨Z,B⟩ := others
        rw [X] at OK
        dsimp only [Bind.bind,Option.bind] at OK ⊢
        cases U : suffixRuns Z m tail with
        | none => simp [U] at OK
        | some R =>
          simpa [U,Bind.bind,Option.bind] using OK
  cases X : witness m q E H d with
  | none => rw [X] at Y; contradiction
  | some pr =>
    obtain ⟨fee,O⟩ := pr
    obtain ⟨S,V,M⟩ := witness_correct X
    have S' : solve m q D H d =some fee := (solve_min_actual H C D small).symm.trans S
    have opt := (solve_exact C (fun i => top _ (List.getElem_mem i.isLt)) fee).mp S'
    have W (U) (J : Valid m H d U) : cost O≤cost U := by
      rw [M]
      exact opt.choose_spec.2.2 U J
    have sm : (∑ i,(O i).card) ≤ (small.map Nat.sqrt).sum := by
      rw [←sqrt_profileOf]
      exact Finset.sum_le_sum (fun i _ => optimum_small V W i)
    let H0 := prefixHoles H O
    have H0c : H0.card+3*mid.length≤Q := by
      have A := prefixHoles_count H O
      change H0.card ≤ _ at A
      omega
    have H0r := prefixHoles_range V Hrange
    obtain ⟨T,B,MB,Cb,_,_,_,_,_⟩ := middleRuns_build H0 mid H0r H0c middle
    have Cq : T.card≤Q := Cb.trans H0c
    rw [X] at Y
    have J : (middleRuns H0 mid).bind
          (fun mr => (suffixRuns mr.1 m tail).map fun s => setRows O++mr.2++s)=some rows := Y
    rw [MB] at J
    have Z : (suffixRuns T m tail).map (fun s => setRows O++B++s)=some rows := J
    cases ST : suffixRuns T m tail with
    | none => rw [ST] at Z; contradiction
    | some R =>
      rw [ST] at Z
      obtain rfl := Option.some.inj Z
      let U := 8192*(p+Q+2)^2
      let V := 8192*(tail.length+T.card+2)^2
      let g := logCredit (m^2)
      have VS := suffixRuns_count ST
      change intervalCount R≤V+tail.length*(T.card+V/2+1+tail.length*g) at VS
      have Vu : V≤U := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      have L := Nat.div_le_div_right (c:=2) Vu
      have X := Nat.mul_le_mul_right g ts
      have Rb : intervalCount R≤ U+p*(Q+U/2+1+p*g) :=
        VS.trans (Nat.add_le_add Vu (Nat.mul_le_mul ts (by omega)))
      have Bc := middleRuns_count MB H0c middle
      rw [intervalCount_append,intervalCount_append,setRows_count]
      change _+_+_≤Q+U+p*(Q+U/2+1+p*g)
      omega

#print axioms staged_output_count
end BurningVerified.FastRecovery
