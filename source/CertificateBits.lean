import CapsBound
open scoped BigOperators
set_option maxHeartbeats 4800000
namespace BurningVerified.Symbolic.Refute.Transport

/-- Order is irrelevant for the cost; every integer scalar carried by a
    pure proof is represented, including constructor tags and row IDs. -/
def proofIntegers : Proof→List ℤ
  | .close us => (0:ℤ)::(us.flatMap fun u=>[(u.1:ℤ),(u.2:ℤ)])
  | .split ts k p q => (2:ℤ)::k::((ts.flatMap fun t=>[(t.1:ℤ),t.2])++proofIntegers p++proofIntegers q)
  | _ => []

theorem proofIntegers_count (C : PayloadCaps) (p : Proof) (H : C.holds p) :
    (proofIntegers p).length=integerFields p := by
  induction p with
  | close us => simp [proofIntegers,integerFields,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm,Nat.add_comm]
  | point bad pins => exact H.elim
  | cut us z p ih => exact H.elim
  | split ts k p q il ir =>
    obtain ⟨_,_,_,L,R⟩ := H
    simp [proofIntegers,integerFields,List.length_flatMap,List.map_const',List.sum_replicate,il L,ir R]
    omega

def fieldCeiling (C : PayloadCaps) (rows width nodes : ℕ) : ℕ :=
  max 2 (max C.mult (max C.level (max C.coeff (max width (rows+nodes)))))

theorem fieldCeiling_mono (C : PayloadCaps) {rows rows' width nodes nodes' : ℕ}
    (H : rows+nodes≤rows'+nodes') :
    fieldCeiling C rows width nodes≤fieldCeiling C rows' width nodes' :=
  max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl H))))

theorem proofIntegers_ceiling (C : PayloadCaps) (p : Proof) (rows width : ℕ)
    (H : C.holds p) (Q : ContextIndices rows width p) :
    ∀ v∈proofIntegers p,v.natAbs≤fieldCeiling C rows width (proofShape p).nodes := by
  induction p generalizing rows with
  | close us =>
    intro v V
    rcases List.mem_cons.mp V with rfl|V
    · simp
    · obtain ⟨u,U,T⟩ := List.mem_flatMap.mp V
      have Ind := Q u U
      have Coef := H.2 u U
      simp only [List.mem_cons,List.not_mem_nil,or_false] at T
      rcases T with rfl|rfl
      · rw [Int.natAbs_natCast]
        have G : u.1≤rows+(proofShape (.close us)).nodes := by omega
        exact G.trans (by unfold fieldCeiling;omega)
      · rw [Int.natAbs_natCast]
        exact Coef.trans (by unfold fieldCeiling;omega)
  | point bad pins => exact H.elim
  | cut us d p ih => exact H.elim
  | split ts k l r il ir =>
    obtain ⟨_,A,K,L,R⟩ := H
    obtain ⟨T,QL,QR⟩ := Q
    intro v V
    rcases List.mem_cons.mp V with rfl|V
    · unfold fieldCeiling
      exact le_max_left _ _
    rcases List.mem_cons.mp V with rfl|V
    · exact K.trans (by unfold fieldCeiling;omega)
    rcases List.mem_append.mp V with V|V
    · rcases List.mem_append.mp V with V|V
      · obtain ⟨t,U,H⟩ := List.mem_flatMap.mp V
        simp only [List.mem_cons,List.not_mem_nil,or_false] at H
        rcases H with rfl|rfl
        · rw [Int.natAbs_natCast]
          exact (T t U).le.trans (by unfold fieldCeiling;omega)
        · exact (A t U).trans (by unfold fieldCeiling;omega)
      · have N : rows+1+(proofShape l).nodes≤rows+(proofShape (.split ts k l r)).nodes := by
          simp [proofShape,Shape.nodes];omega
        exact (il (rows+1) L QL v V).trans (fieldCeiling_mono C N)
    · have N : rows+1+(proofShape r).nodes≤rows+(proofShape (.split ts k l r)).nodes := by
        simp [proofShape,Shape.nodes];omega
      exact (ir (rows+1) R QR v V).trans (fieldCeiling_mono C N)

def integerBitUnits (xs : List ℤ) : ℕ :=
  (xs.map (fun z=>z.natAbs.log2+2)).sum

theorem integerBitUnits_bound (xs : List ℤ) (B : ℕ) (X : ∀ z∈xs,z.natAbs≤B) :
    integerBitUnits xs≤xs.length*(B.log2+2) := by
  induction xs with
  | nil => simp [integerBitUnits]
  | cons z xs ih =>
    have R := X z (by simp)
    have T : z.natAbs.log2≤B.log2 := by
      by_cases N : z.natAbs=0
      · simp [N]
      · have P : B≠0 := by omega
        exact (Nat.le_log2 P).mpr ((Nat.log2_self_le N).trans R)
    have Z := ih (fun u U=>X u (List.mem_cons_of_mem _ U))
    unfold integerBitUnits at Z ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem certificate_field_bits (C : PayloadCaps) (A : Numbered) (p : Proof)
    (H : C.holds p) (P : Planar.purePlanarTree p=true) (K : checkNumbered A p=true) :
    integerBitUnits (proofIntegers p)≤
      (proofShape p).nodes*localFields C*((fieldCeiling C A.rows.length A.width (proofShape p).nodes).log2+2) := by
  have Q := pure_check_context A.width A.rows p P (Bool.and_eq_true_iff.mp K).2
  refine (integerBitUnits_bound _ _ (proofIntegers_ceiling C p _ _ H Q)).trans ?_
  rw [proofIntegers_count C p H]
  exact Nat.mul_le_mul_right _ (integerFields_bound C p H)

#print axioms certificate_field_bits
end BurningVerified.Symbolic.Refute.Transport
