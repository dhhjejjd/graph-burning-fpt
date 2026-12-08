import FarkasEncode
import GramCertificate
open scoped BigOperators
set_option maxHeartbeats 5400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def augmentedInt (n : ℕ) (r : Row) : Fin (n+1)→ℤ :=
  Fin.cons r.rhs (coeffOf n r.terms)

def contradictInt (n : ℕ) : Fin (n+1)→ℤ :=
  Fin.cons (-1) 0

theorem augmentedInt_cast (n : ℕ) (r : Row) :
    (fun i=>(augmentedInt n r i:ℚ))=augmentedRow n r := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl

theorem contradictInt_cast (n : ℕ) :
    (fun i=>(contradictInt n i:ℚ))=contradictionVector n := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [contradictInt,contradictionVector]

theorem augmentedInt_height (n h : ℕ) (r : Row) (B : rowHeight n h r) :
    ∀ i,fitsHeight h (augmentedInt n r i) := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact B.1
  · exact B.2 j

theorem contradictInt_height (n h : ℕ) : ∀ i,fitsHeight h (contradictInt n i) := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [contradictInt,fitsHeight,one_le_pow₀ (show 1≤(2:ℕ) by decide)]
  · simp [contradictInt,fitsHeight]

def farkasHeight (d h : ℕ) := (d+1)*(2*(d+1)+2*h)

def supportArray (A : Numbered) {s : ℕ} (j : Fin s→Fin A.rows.length) :
    Matrix (Fin (A.width+1)) (Fin s) ℤ := fun i k=>augmentedInt A.width (A.rows.get (j k)) i

def supportUses (A : Numbered) {s : ℕ} (j : Fin s→Fin A.rows.length) : List Use :=
  encodedUses j (gramWeights (supportArray A j) (contradictInt A.width))

def reconstructSupport (A : Numbered) {s : ℕ} (idx : Fin s→ℕ) : Option (List Use) :=
  if R : (∀ i,idx i<A.rows.length) ∧ s≤A.width+1 then
    let us := supportUses A (fun i=>⟨idx i,R.1 i⟩)
    if checkNumbered A (.close us) then some us else none
  else none

theorem reconstructSupport_sound (A : Numbered) {s : ℕ} (idx : Fin s→ℕ) (us : List Use)
    (H : reconstructSupport A idx=some us) : checkNumbered A (.close us)=true ∧ us.length≤A.width+1 := by
  unfold reconstructSupport at H
  split at H
  · rename_i R
    dsimp only at H
    split at H
    · rename_i T
      cases H
      exact ⟨T,by simpa [supportUses,encodedUses] using R.2⟩
    · contradiction
  · contradiction

/-- A small original-row rational-emptiness certificate always exists.
    No Fourier or LP time bound is asserted by this theorem. -/
theorem reconstructSupport_exists (A : Numbered) (h : ℕ)
    (W : wellScoped A.width A.rows) (B : matrixHeight A h) (N : ¬RationalFeasible A.rows) :
    ∃ (s : ℕ) (idx : Fin s→ℕ) (us : List Use),reconstructSupport A idx=some us ∧
      ∀ u∈us,u.2≤2^(farkasHeight A.width h) := by
  classical
  let d := A.width
  obtain ⟨s,w,L,P,I⟩ := rational_false_sparse_cone A W N
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let idx : Fin s.card → Fin A.rows.length := fun j=>(e j).val
  let M : Matrix (Fin (d+1)) (Fin s.card) ℤ := fun i j=>augmentedInt d (A.rows.get (idx j)) i
  let b := contradictInt d
  let x := fun j=>w (idx j)
  have I' : LinearIndependent ℚ (fun j : Fin s.card=>fun i : Fin (d+1)=>(M i j:ℚ)) := by
    have K := I.comp e e.injective
    convert K using 1
    funext j
    exact augmentedInt_cast d _
  have S : colEval M x=(fun i=>(b i:ℚ)) := by
    have Q : (∑ j : Fin s.card,x j • augmentedRow d (A.rows.get (idx j)))=contradictionVector d := by
      have D : ∑ j : s,w j.val • augmentedRow d (A.rows.get j.val)=contradictionVector d :=
        (Finset.sum_finset_coe _ s).trans P.2
      exact (Equiv.sum_comp e (fun j=>w j.val • augmentedRow d (A.rows.get j.val))).trans D
    funext i
    have K := congrFun Q i
    change colEval M x i=(contradictInt d i:ℚ)
    rw [congrFun (contradictInt_cast d) i]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at K
    change (∑ j,(augmentedInt d (A.rows.get (idx j)) i:ℚ)*x j)=_
    simp only [show ∀ j,(augmentedInt d (A.rows.get (idx j)) i:ℚ)=augmentedRow d (A.rows.get (idx j)) i
      from fun j=>congrFun (augmentedInt_cast d _) i]
    simpa only [mul_comm] using K
  have H : ∀ i j,fitsHeight h (M i j) :=
    fun i j=>augmentedInt_height d h _ (B _ (List.get_mem _ _)) i
  have F : ∀ j,0≤x j := fun j=>(P.1 _ (e j).prop).le
  let c := gramDen M
  let z := gramWeights M b
  obtain ⟨C,D,E⟩ := gramWeights_spec M b x I' S F H (contradictInt_height d h)
  change ∀ j,(z j:ℚ)=(c:ℚ)*x j at E
  have Q : ∑ j,(z j:ℚ) • augmentedRow d (A.rows.get (idx j))=(c:ℚ) • contradictionVector d := by
    simp_rw [E,mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    have T : ∑ j : s,w j.val • augmentedRow d (A.rows.get j.val)=contradictionVector d :=
      (Finset.sum_finset_coe _ s).trans P.2
    exact (Equiv.sum_comp e (fun j=>w j.val • augmentedRow d (A.rows.get j.val))).trans T
  have Bound : determinantHeight s.card ((d+1)+h+h)≤farkasHeight d h := by
    unfold determinantHeight farkasHeight
    exact Nat.mul_le_mul L (by omega)
  have C' := weighted_encoded_close A W idx z c C Q
  refine ⟨s.card,fun i=>(idx i).val,encodedUses idx z,?_,?_⟩
  · have T : (∀ i : Fin s.card,(idx i).val<A.rows.length) ∧ s.card≤A.width+1 :=
      ⟨fun i=>(idx i).isLt,L⟩
    unfold reconstructSupport
    rw [dif_pos T]
    have Eq : (fun i : Fin s.card=> (⟨(idx i).val,T.1 i⟩ : Fin A.rows.length))=idx := by
      funext i; rfl
    rw [Eq]
    change (if checkNumbered A (.close (encodedUses idx z)) then some (encodedUses idx z) else none)=_
    rw [if_pos C']
  · intro u U
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp U
    exact (D j).trans (Nat.pow_le_pow_right (by decide) Bound)

theorem small_farkas_original (A : Numbered) (h : ℕ)
    (W : wellScoped A.width A.rows) (B : matrixHeight A h) (N : ¬RationalFeasible A.rows) :
    ∃ us,checkNumbered A (.close us)=true ∧ us.length≤A.width+1 ∧
      ∀ u∈us,u.2≤2^(farkasHeight A.width h) := by
  obtain ⟨s,idx,us,C,D⟩ := reconstructSupport_exists A h W B N
  have F := reconstructSupport_sound A idx us C
  exact ⟨us,F.1,F.2,D⟩

#print axioms reconstructSupport_sound
#print axioms reconstructSupport_exists
#print axioms small_farkas_original
end BurningVerified.Symbolic.Refute.Transport
