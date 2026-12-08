import BucketSpace

namespace BurningVerified.Volume

/-- A directed order on occupancy, not an order on contents. -/
def BucketGrows {n : ℕ} (B D : DepthBucket n) : Prop :=
  ∀ d, (B.atDepth d).length≤(D.atDepth d).length

theorem bucketGrows_refl {n : ℕ} (B : DepthBucket n) : BucketGrows B B :=
  fun _ => le_rfl

theorem BucketGrows.trans {n : ℕ} {B C D : DepthBucket n}
    (T : BucketGrows B C) (S : BucketGrows C D) : BucketGrows B D :=
  fun d => (T d).trans (S d)

theorem bucketPlace_grows {n : ℕ} (B : DepthBucket n) (cap : ℕ) (key : CompactKey n) :
    BucketGrows B (B.place cap key) := by
  unfold DepthBucket.place
  split
  · rename_i P
    intro d
    by_cases E : key.1=d
    · subst d
      simp only [DepthBucket.atDepth,Array.getElem?_setIfInBounds_self_of_lt P.2,
        Option.getD_some,List.length_cons]
      exact Nat.le_succ _
    · simp [DepthBucket.atDepth,Array.getElem?_setIfInBounds_ne E]
  · exact bucketGrows_refl B

theorem setProbe_le_length {n : ℕ} (U : Finset (Fin n)) (C : List (Finset (Fin n))) :
    (setProbe U C).2≤C.length := by
  induction C with
  | nil => exact le_rfl
  | cons y ys I =>
    by_cases E : U=y
    · simp [setProbe,E]
    · simp only [setProbe,if_neg E,List.length_cons]
      omega

def BucketHeightBound {n : ℕ} (B : DepthBucket n) (h : ℕ) : Prop :=
  ∀ d,(B.atDepth d).length≤h

def BucketWorkBound {n : ℕ} {β : Type} (B : DepthBucket n) (r : ProbeRun (DepthBucket n) β) : Prop :=
  BucketGrows B r.cache ∧ ∀ h, BucketHeightBound r.cache h → r.setTests≤r.queries*h

theorem probeScan_work {n : ℕ} {α β : Type} (f : α→DepthBucket n→ProbeRun (DepthBucket n) β)
    (xs : List α) (B : DepthBucket n) (H : ∀ a∈xs,∀ D,BucketWorkBound D (f a D)) :
    BucketWorkBound B (probeScan f xs B) := by
  induction xs generalizing B with
  | nil => exact ⟨bucketGrows_refl B,by simp [probeScan]⟩
  | cons a as I =>
    have J := H a (by simp) B
    cases E : (f a B).answer with
    | some y => simpa only [probeScan,E] using J
    | none =>
      obtain ⟨D,T⟩ := I (f a B).cache (fun a M => H a (by simp [M]))
      simp only [probeScan,E,BucketWorkBound]
      refine ⟨J.1.trans D,?_⟩
      intro h F
      rw [Nat.add_mul]
      exact Nat.add_le_add (J.2 h (fun d => (D d).trans (F d))) (T h F)

theorem bucketSearch_work {n : ℕ} (cut : ResidualCut n) (cap : ℕ) (rows : List (TaggedRow n))
    (d : ℕ) (U : Finset (Fin n)) (B : DepthBucket n) :
    BucketWorkBound B (probeSearch (bucketProbeOps cap) cut rows d U B) := by
  induction rows generalizing d U B with
  | nil => exact ⟨bucketGrows_refl B,by simp [probeSearch]⟩
  | cons row rows I =>
    have E : ((bucketProbeOps cap).lookup (d,U) B).2.1≤(B.atDepth d).length :=
      setProbe_le_length U (B.atDepth d)
    by_cases T : ((bucketProbeOps cap).lookup (d,U) B).1=true
    · simp only [probeSearch,if_pos T,BucketWorkBound,one_mul]
      exact ⟨bucketGrows_refl B,fun h H => E.trans (H d)⟩
    · by_cases P : cut (row::rows) U=true
      · simp only [probeSearch,if_neg T,if_pos P,BucketWorkBound,one_mul]
        have G := bucketPlace_grows B cap (d,U)
        exact ⟨G,fun h H => E.trans ((G d).trans (H d))⟩
      · simp only [probeSearch,if_neg T,if_neg P,BucketWorkBound]
        let f := fun (a : Fin n × Finset (Fin n)) D =>
          let R := probeSearch (bucketProbeOps cap) cut rows (d-1) (U\a.2) D
          {R with answer := R.answer.map (a.1::·)}
        let S := probeScan f row B
        have X : BucketWorkBound B S := probeScan_work f row B (fun a _ D => I (d-1) (U\a.2) D)
        let D := if S.answer.isNone then S.cache.place cap (d,U) else S.cache
        have G : BucketGrows S.cache D := by
          unfold D
          split
          · exact bucketPlace_grows _ _ _
          · exact bucketGrows_refl _
        change BucketGrows B D ∧ ∀ h, BucketHeightBound D h →
          ((bucketProbeOps cap).lookup (d,U) B).2.1+S.setTests≤(1+S.queries)*h
        have XX : BucketGrows B S.cache := X.1
        refine ⟨XX.trans G,?_⟩
        intro h F
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (E.trans (((XX.trans G) d).trans (F d)))
          (X.2 h (fun e => (G e).trans (F e)))

def DepthBucket.height {n : ℕ} (B : DepthBucket n) : ℕ :=
  (Finset.range B.cells.size).sup fun d => (B.atDepth d).length

theorem bucketHeight_bound {n : ℕ} (B : DepthBucket n) : BucketHeightBound B B.height := by
  intro d
  by_cases E : d<B.cells.size
  · exact Finset.le_sup (f := fun d => (B.atDepth d).length) (Finset.mem_range.mpr E)
  · simp [DepthBucket.atDepth,Array.getElem?_eq_none (Nat.le_of_not_gt E)]

theorem bucketRoot_work {n : ℕ} (cut : ResidualCut n) (cap : ℕ)
    (rows : List (TaggedRow n)) (U : Finset (Fin n)) :
    let R := bucketRoot cut cap rows U
    R.setTests≤R.queries*R.cache.height :=
  (bucketSearch_work cut cap rows rows.length U _).2 _ (bucketHeight_bound _)

#print axioms bucketPlace_grows
#print axioms bucketSearch_work
#print axioms bucketRoot_work
end BurningVerified.Volume
