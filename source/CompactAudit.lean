import CompactCapRaw
import ResidualAudit

namespace BurningVerified.Volume.CompactAudit
open CacheAudit

/-- The exact-representation theorem must not be extended to imported
    depth-only keys from a different starting table. -/
theorem reset_between_tables :
    let U : Finset (Fin 2) := {0}
    let never : ResidualCut 2 := fun _ _ => false
    let C := (compactMemoRoot never rows1 U).cache
    (compactMemoRoot never rows1 U).answer=none ∧
    (compactMemo never rows0 rows0.length U C).answer=none ∧
    (compactMemoRoot never rows0 U).answer=some [0] := by decide

/-- A zero-entry cap suppresses writes but does not invent a failure. -/
theorem positive_works_without_cache :
    let U : Finset (Fin 2) := {0}
    let R := compactCappedRoot (fun _ _ => false) 0 rows0 U
    R.answer=some [0] ∧ R.cache.length=0 := by decide

#print axioms reset_between_tables
#print axioms positive_works_without_cache
end BurningVerified.Volume.CompactAudit
