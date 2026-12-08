import CompactSize

namespace BurningVerified.Symbolic
universe u
variable {ι : Type u}

/-- Independent two-branch constraints model the pattern that made the
    Cartesian-product backend blow up. The statement is about emitted
    systems, not distinct feasible sets. -/
def dichotomy (i : ι) : Formula ι :=
  .any [.le (.var i) (.lit 0), .le (.lit 1) (.var i)]

theorem join_length (xs ys : List (List (Guard ι))) :
    (joinSystems xs ys).length=xs.length*ys.length :=
  flat_length_const _ _ _ (fun _ _ => by simp)

theorem dnf_dichotomies (ids : List ι) :
    ((Formula.all (ids.map dichotomy)).systems).length = 2^ids.length := by
  change (allSystems (ids.map dichotomy)).length = _
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.map_cons,allSystems,join_length,ih,List.length_cons,Nat.pow_succ]
    change 2*2^ids.length=2^ids.length*2
    exact Nat.mul_comm _ _

theorem compact_dichotomies (B : ι → ℕ) (ids : List ι) :
    (Guarded.encode B (.all (ids.map dichotomy))).length = 3+10*ids.length := by
  have E : (Guarded.family B (ids.map dichotomy)).length = 9*ids.length := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      simp only [List.map_cons,Guarded.family,List.length_append,ih,List.length_cons]
      change 9+9*ids.length=9*(ids.length+1)
      omega
  simp only [Guarded.encode,Guarded.rows,Guarded.flag,List.length_cons,List.length_nil,
    List.length_append,List.length_map,E]
  omega

#print axioms dnf_dichotomies
#print axioms compact_dichotomies
end BurningVerified.Symbolic
