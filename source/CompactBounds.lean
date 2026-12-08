import CompactWork

namespace BurningVerified.Volume

def DepthWorkBound {n : ℕ} {β : Type} (C : CompactCache n) (M : CompactMeter n β) : Prop :=
  C <:+ M.run.cache ∧ M.depthTests≤M.queries*M.run.cache.length

theorem scan_work_bound {n : ℕ} {α β : Type} (f : α→CompactCache n→CompactMeter n β)
    (xs : List α) (C : CompactCache n)
    (H : ∀ a∈xs,∀ D,DepthWorkBound D (f a D)) :
    DepthWorkBound C (meterScan f xs C) := by
  induction xs generalizing C with
  | nil => exact ⟨⟨[],rfl⟩,by simp [meterScan]⟩
  | cons a xs I =>
    obtain ⟨S,B⟩ := H a (by simp) C
    cases E : (f a C).run.answer with
    | some x => simpa [meterScan,E,DepthWorkBound] using And.intro S B
    | none =>
      obtain ⟨T,D⟩ := I (f a C).run.cache (fun x X => H x (by simp [X]))
      simp only [meterScan,E,DepthWorkBound]
      refine ⟨S.trans T,?_⟩
      rw [Nat.add_mul]
      exact Nat.add_le_add (B.trans (Nat.mul_le_mul_left _ T.length_le)) D

theorem meteredCompact_work {n : ℕ} (cut : ResidualCut n) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    DepthWorkBound C (meteredCompact cut rows d U C) := by
  induction rows generalizing d U C with
  | nil => exact ⟨⟨[],rfl⟩,by simp [meteredCompact]⟩
  | cons row rows I =>
    let p := lookupProbe (d,U) C
    have P : p.2.1≤C.length := (lookupProbe_valid (d,U) C).2.2
    by_cases H : p.1=true
    · have H' : (lookupProbe (d,U) C).1=true := H
      simpa [meteredCompact,H',DepthWorkBound] using And.intro (show C <:+ C from ⟨[],rfl⟩) P
    · have H' : ¬(lookupProbe (d,U) C).1=true := H
      by_cases E : cut (row::rows) U=true
      · simp only [meteredCompact,DepthWorkBound,if_neg H',if_pos E,one_mul,List.length_cons]
        exact ⟨List.suffix_cons _ _,P.trans (Nat.le_succ _)⟩
      · simp only [meteredCompact,if_neg H',if_neg E,DepthWorkBound]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := meteredCompact cut rows (d-1) (U\a.2) D
          {R with run := {R.run with answer := R.run.answer.map (a.1::·)}}
        let S := meterScan f row C
        have ⟨F,B⟩ := scan_work_bound f row C (fun a _ D => by
          change DepthWorkBound D (meteredCompact cut rows (d-1) (U\a.2) D)
          exact I _ _ _)
        let D : CompactCache n := if S.run.answer.isNone then (d,U)::S.run.cache else S.run.cache
        have DSub : S.run.cache <:+ D := by
          unfold D
          split
          · exact List.suffix_cons _ _
          · exact ⟨[],rfl⟩
        change C <:+ D ∧ p.2.1+S.depthTests≤(1+S.queries)*D.length
        have F' : C <:+ S.run.cache := F
        have B' : S.depthTests≤S.queries*S.run.cache.length := B
        refine ⟨F'.trans DSub,?_⟩
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (P.trans (F'.trans DSub).length_le)
          (B'.trans (Nat.mul_le_mul_left _ DSub.length_le))

theorem meteredCompactRoot_work {n : ℕ} (cut : ResidualCut n) (rows : List (TaggedRow n))
    (U : Finset (Fin n)) :
    let M := meteredCompact cut rows rows.length U []
    M.depthTests≤M.queries*(rows.length*2^n) := by
  let M := meteredCompact cut rows rows.length U []
  have W : M.depthTests≤M.queries*M.run.cache.length :=
    (meteredCompact_work cut rows rows.length U []).2
  have P : M.run=compactMemoRoot cut rows U := meteredCompact_projection cut rows rows.length U []
  have B : M.run.cache.length≤rows.length*2^n := by
    rw [P]
    exact compactMemoRoot_space cut rows U
  exact W.trans (Nat.mul_le_mul_left _ B)

/-- Logical ball positions referenced by the old keys, counting a shared
    suffix once per key. This is explicitly *not* allocated heap space. -/
def referencedBallSlots {n : ℕ} (D : FailureCache n) : ℕ :=
  (D.map fun key => (key.1.map List.length).sum).sum

def depthMass {n : ℕ} (C : CompactCache n) : ℕ := (C.map Prod.fst).sum

theorem descending_row_sizes {n : ℕ} (edge : Fin n→Fin n→Bool) (k : ℕ)
    (row : TaggedRow n) (H : row∈descendingRows edge k) : row.length=n := by
  induction k with
  | zero => simp [descendingRows] at H
  | succ k I =>
    change row∈taggedBalls edge k::descendingRows edge k at H
    rcases List.mem_cons.mp H with rfl|W
    · simp [taggedBalls]
    · exact I W

theorem referencedBallSlots_eq {n : ℕ} (edge : Fin n→Fin n→Bool) (k : ℕ)
    (D : FailureCache n) (Scope : ScopedCache (descendingRows edge k) D) :
    referencedBallSlots D=depthMass (packCache D)*n := by
  have rowSum (r : List (TaggedRow n)) (H : ∀ b∈r,b.length=n) :
      (r.map List.length).sum=r.length*n := by
    induction r with
    | nil => simp
    | cons a r I =>
      have A := H a (by simp)
      have T := I (fun b B => H b (by simp [B]))
      simp [A,T,Nat.succ_mul,Nat.add_comm]
  induction D with
  | nil => simp [referencedBallSlots,depthMass,packCache]
  | cons z D I =>
    have S : z.1 <:+ descendingRows edge k := Scope z (by simp)
    have B := rowSum z.1 (fun b T => descending_row_sizes edge k b (S.sublist.subset T))
    have W := I (fun x X => Scope x (by simp [X]))
    change (z.1.map List.length).sum+referencedBallSlots D =
      (z.1.length+depthMass (packCache D))*n
    rw [B,W,Nat.add_mul]

#print axioms meteredCompactRoot_work
#print axioms referencedBallSlots_eq
end BurningVerified.Volume
