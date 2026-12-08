import AutoBand
import SliceSize
set_option maxHeartbeats 2300000
namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def padTotal (b : ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => b+2+padTotal (b+1) k

theorem padTotal_linear (b j k : ℕ) :
    padTotal (b+j) k=padTotal b k+j*k := by
  induction k generalizing b with
  | zero => simp [padTotal]
  | succ k ih =>
    have E : b+j+1=b+1+j := by omega
    rw [padTotal,padTotal,E,ih,Nat.mul_succ]
    omega

theorem padTotal_double (b k : ℕ) :
    2*padTotal b k=2*k*(b+2)+k*(k-1) := by
  induction k with
  | zero => simp [padTotal]
  | succ k ih =>
    rw [padTotal,padTotal_linear b 1 k]
    simp only [Nat.mul_add]
    rw [ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

def nodeSum (ps : List Proof) : ℕ := (ps.map (fun p=>(proofShape p).nodes)).sum
def leafSum (ps : List Proof) : ℕ := (ps.map (fun p=>(proofShape p).leaves)).sum

theorem compileInside_counts {n : ℕ} (a : Fin (n+1)→ℤ) (above : Proof)
    (base : List Row) (lo : ℤ) (ps : List Proof) (p : Proof)
    (E : compileInside a above base lo ps=some p) :
    (proofShape p).nodes=(proofShape above).nodes+ps.length+nodeSum ps+
      padTotal base.length ps.length ∧
    (proofShape p).leaves=(proofShape above).leaves+leafSum ps := by
  induction ps generalizing base lo p with
  | nil =>
    unfold compileInside at E
    split at E
    · cases E
      simp [nodeSum,leafSum,padTotal]
    · contradiction
  | cons q ps ih =>
    unfold compileInside at E
    cases L : compileGuarded a lo 0 1 (activeRows a lo base) q with
    | none => simp [L] at E
    | some l =>
      cases R : compileInside a above (before a lo::base) (lo+1) ps with
      | none => simp [L,R] at E
      | some r =>
        have F : Proof.split (denseTerms a) lo l r=p := by simpa [L,R] using E
        subst p
        have G : compileSlice a lo 0 1 (activeRows a lo base) q=some l := by
          unfold compileGuarded at L
          split at L
          · exact L
          · contradiction
        have T := compileSlice_shape a lo 0 1 _ q l G
        obtain ⟨U,V⟩ := ih _ _ _ R
        simp only [List.length_cons] at U
        simp only [proofShape,Shape.nodes,Shape.leaves,T,prefix_nodes,prefix_leaves,U,V,
          nodeSum,leafSum,List.map_cons,List.sum_cons,List.length_cons,padTotal,
          activeRows]
        omega

/-- Exact count for the generated representation, not a claim of minimality
    among arbitrary proofs. Includes the extra rows from earlier right guards. -/
theorem compileWindow_counts {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) (lo : ℤ)
    (ps : List Proof) (below above p : Proof)
    (E : compileWindow a base lo ps below above=some p) :
    (proofShape p).nodes=(proofShape below).nodes+(proofShape above).nodes+
      (ps.length+1)+nodeSum ps+padTotal base.length ps.length ∧
    (proofShape p).leaves=(proofShape below).leaves+(proofShape above).leaves+leafSum ps := by
  unfold compileWindow at E
  split at E
  · cases R : compileInside a above base lo ps with
    | none => simp [R] at E
    | some q =>
      have F : Proof.split (denseTerms a) (lo-1) below q=p := by simpa [R] using E
      subst p
      obtain ⟨U,V⟩ := compileInside_counts a above base lo ps q R
      simp only [proofShape,Shape.nodes,Shape.leaves,U,V]
      omega
  · contradiction

#print axioms padTotal_double
#print axioms compileWindow_counts
end BurningVerified.Symbolic.Refute.Transport
