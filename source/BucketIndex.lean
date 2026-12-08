import CompactCap

namespace BurningVerified.Volume

/-- Newest first, and consuming only entries of the specified depth. -/
def sameDepth {n : ℕ} (d : ℕ) (C : CompactCache n) : List (Finset (Fin n)) :=
  C.filterMap fun p => if p.1=d then some p.2 else none

def setProbe {n : ℕ} (U : Finset (Fin n)) : List (Finset (Fin n)) → Bool × ℕ
  | [] => (false,0)
  | V::vs => if U=V then (true,1) else
      let r := setProbe U vs
      (r.1,1+r.2)

def localProbe {n : ℕ} (key : CompactKey n) (C : CompactCache n) : Bool × ℕ :=
  let p := lookupProbe key C
  (p.1,p.2.2)

theorem setProbe_sameDepth {n : ℕ} (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    setProbe U (sameDepth d C)=localProbe (d,U) C := by
  induction C with
  | nil => rfl
  | cons p C I =>
    obtain ⟨e,V⟩ := p
    by_cases D : d=e
    · subst e
      simp only [sameDepth,List.filterMap_cons] at *
      by_cases E : U=V
      · simp [setProbe,localProbe,lookupProbe,E]
      · simp [setProbe,localProbe,lookupProbe,E] at *
        exact ⟨congrArg Prod.fst I,congrArg Prod.snd I⟩
    · have D' : e≠d := Ne.symm D
      simpa [sameDepth,D',D,localProbe,lookupProbe] using I

theorem localProbe_hit {n : ℕ} (key : CompactKey n) (C : CompactCache n) :
    (localProbe key C).1 = true ↔ key∈C := by
  change (lookupProbe key C).1 = true ↔ _
  rw [(lookupProbe_valid key C).1]
  simp

/-- Exactly one bucket lookup per query. No old complete-key list is stored. -/
structure DepthBucket (n : ℕ) where
  cells : Array (List (Finset (Fin n)))
  count : ℕ

def DepthBucket.empty (n k : ℕ) : DepthBucket n :=
  ⟨Array.replicate (k+1) [],0⟩

def DepthBucket.atDepth {n : ℕ} (B : DepthBucket n) (d : ℕ) : List (Finset (Fin n)) :=
  (B.cells[d]?).getD []

def DepthBucket.probe {n : ℕ} (key : CompactKey n) (B : DepthBucket n) : Bool × ℕ :=
  setProbe key.2 (B.atDepth key.1)

def DepthBucket.place {n : ℕ} (cap : ℕ) (key : CompactKey n) (B : DepthBucket n) :
    DepthBucket n :=
  if B.count<cap ∧ key.1<B.cells.size then
    ⟨B.cells.setIfInBounds key.1 (key.2::B.atDepth key.1),B.count+1⟩ else B

/-- The flat list is ghost state in this relation, never part of the executable index. -/
def BucketRep {n : ℕ} (k : ℕ) (B : DepthBucket n) (C : CompactCache n) : Prop :=
  B.cells.size=k+1 ∧ B.count=C.length ∧ ∀ d, B.atDepth d=sameDepth d C

theorem BucketRep.empty (n k : ℕ) : BucketRep k (DepthBucket.empty n k) [] := by
  refine ⟨by simp [DepthBucket.empty],rfl,?_⟩
  intro d
  simp only [DepthBucket.atDepth,DepthBucket.empty,Array.getElem?_replicate]
  split <;> rfl

theorem BucketRep.probe {n k : ℕ} {B : DepthBucket n} {C : CompactCache n}
    (H : BucketRep k B C) (key : CompactKey n) : B.probe key=localProbe key C := by
  simp [DepthBucket.probe,H.2.2 key.1,setProbe_sameDepth]

theorem BucketRep.place {n k : ℕ} {B : DepthBucket n} {C : CompactCache n}
    (H : BucketRep k B C) (cap : ℕ) (key : CompactKey n) (D : key.1≤k) :
    BucketRep k (B.place cap key) (storeCompact cap key C) := by
  have A : key.1<B.cells.size := by rw [H.1]; omega
  by_cases F : C.length<cap
  · simp only [DepthBucket.place,H.2.1,F,A,and_self,if_true,storeCompact]
    refine ⟨by simpa using H.1,rfl,?_⟩
    intro d
    by_cases E : key.1=d
    · subst d
      simpa only [DepthBucket.atDepth,Array.getElem?_setIfInBounds_self_of_lt A,
        Option.getD_some,sameDepth,List.filterMap_cons,if_true] using
        congrArg (key.2::·) (H.2.2 key.1)
    · simpa only [DepthBucket.atDepth,Array.getElem?_setIfInBounds_ne E,
        sameDepth,List.filterMap_cons,if_neg E] using H.2.2 d
  · have G : ¬(B.count<cap ∧ key.1<B.cells.size) := fun P => F (H.2.1 ▸ P.1)
    simpa [DepthBucket.place,G,storeCompact,F] using H

#print axioms setProbe_sameDepth
#print axioms BucketRep.empty
#print axioms BucketRep.probe
#print axioms BucketRep.place
end BurningVerified.Volume
