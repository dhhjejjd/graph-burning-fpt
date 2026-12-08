import BucketIndex

namespace BurningVerified.Volume

/-- A logical trace for review. The executable lookup only keeps the count. -/
def bucketVisited {n : ℕ} (U : Finset (Fin n)) : List (Finset (Fin n))→List (Finset (Fin n))
  | [] => []
  | Y::Ys => Y :: if U=Y then [] else bucketVisited U Ys

def listVisited {n : ℕ} (d : ℕ) (U : Finset (Fin n)) : CompactCache n→List (Finset (Fin n))
  | [] => []
  | (e,Y)::ys => if d=e then Y :: if U=Y then [] else listVisited d U ys
    else listVisited d U ys

theorem bucketVisited_eq {n : ℕ} (d : ℕ) (U : Finset (Fin n)) (C : CompactCache n) :
    bucketVisited U (sameDepth d C)=listVisited d U C := by
  induction C with
  | nil => rfl
  | cons key C I =>
    obtain ⟨e,Y⟩ := key
    by_cases E : d=e
    · subst e
      simp [sameDepth, bucketVisited,listVisited] at I ⊢
      rw [I]
    · have F := Ne.symm E
      simpa [sameDepth,E,F,listVisited] using I

theorem bucketVisited_length {n : ℕ} (U : Finset (Fin n)) (Ys : List (Finset (Fin n))) :
    (bucketVisited U Ys).length=(setProbe U Ys).2 := by
  induction Ys with
  | nil => rfl
  | cons Y ys I =>
    by_cases E : U=Y <;> simp [bucketVisited,setProbe,E,I,Nat.add_comm]

theorem BucketRep.exact_visit_order {n k : ℕ} {B : DepthBucket n} {C : CompactCache n}
    (H : BucketRep k B C) (d : ℕ) (U : Finset (Fin n)) :
    bucketVisited U (B.atDepth d)=listVisited d U C := by
  rw [H.2.2,bucketVisited_eq]

/-- A per-bucket interpretation of cap one would insert both keys.
    Our counter forbids the second insertion even in a different bucket. -/
example :
    let A := (DepthBucket.empty 2 2).place 1 (1,({0} : Finset (Fin 2)))
    let B := A.place 1 (2,({1} : Finset (Fin 2)))
    B.count=1 ∧ B.atDepth 1=[{0}] ∧ B.atDepth 2=[] := by decide

/-- Deliberately out-of-range requests cannot corrupt the global count. -/
example :
    let B := (DepthBucket.empty 2 2).place 4 (3,({1} : Finset (Fin 2)))
    B.count=0 ∧ B.atDepth 3=[] := by decide

#print axioms BucketRep.exact_visit_order
#print axioms bucketVisited_length
end BurningVerified.Volume
