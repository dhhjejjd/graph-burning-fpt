import PlanarWidthGuarantee
set_option maxHeartbeats 2800000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier Planar

/-- An arbitrary integral linear map, represented by its rows. -/
def ColumnMap (small large : ℕ) (C : ℕ→List (Term ℕ)) : Prop :=
  ∀ j<small,∀ t∈C j,t.1<large

def readColumns (C : ℕ→List (Term ℕ)) (x : ℕ→ℚ) : ℕ→ℚ :=
  fun j=>lin x (C j)

def RationalMap (C : ℕ→List (Term ℕ)) (source dest : List Row) : Prop :=
  ∀ x,System x dest → System (readColumns C x) source

theorem low_columns (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (k : ℤ) (x : ℕ→ℚ) :
    Holds x (low (liftTerms C ts) k) ↔ Holds (readColumns C x) (low ts k) := by
  change lin x (liftTerms C ts)≤(k:ℚ) ↔ _
  rw [lin_liftTerms]
  rfl

theorem high_columns (C : ℕ→List (Term ℕ)) (ts : List (Term ℕ)) (k : ℤ) (x : ℕ→ℚ) :
    Holds x (high (liftTerms C ts) k) ↔ Holds (readColumns C x) (high ts k) := by
  unfold Holds high
  simp only [lin_scale,lin_liftTerms]
  rfl

theorem map_low (C : ℕ→List (Term ℕ)) {source dest : List Row}
    (M : RationalMap C source dest) (ts : List (Term ℕ)) (k : ℤ) :
    RationalMap C (low ts k::source) (low (liftTerms C ts) k::dest) := by
  intro x H r R
  rcases List.mem_cons.mp R with rfl|R
  · exact (low_columns C ts k x).mp (H _ (by simp))
  · exact M x (fun q Q=>H q (List.mem_cons_of_mem _ Q)) r R

theorem map_high (C : ℕ→List (Term ℕ)) {source dest : List Row}
    (M : RationalMap C source dest) (ts : List (Term ℕ)) (k : ℤ) :
    RationalMap C (high ts k::source) (high (liftTerms C ts) k::dest) := by
  intro x H r R
  rcases List.mem_cons.mp R with rfl|R
  · exact (high_columns C ts k x).mp (H _ (by simp))
  · exact M x (fun q Q=>H q (List.mem_cons_of_mem _ Q)) r R

theorem checked_pure_split (w : ℕ) (rows : List Row) (ts : List (Term ℕ)) (k : ℤ) (p q : Proof)
    (W : wellScoped w rows) (S : ∀ t∈ts,t.1<w)
    (L : checkNumbered ⟨w,low ts k::rows⟩ p=true)
    (R : checkNumbered ⟨w,high ts k::rows⟩ q=true) :
    checkNumbered ⟨w,rows⟩ (.split ts k p q)=true := by
  have T : ts.all (fun t=>decide (t.1<w))=true :=
    List.all_eq_true.mpr (fun t U=>decide_eq_true (S t U))
  simp only [checkNumbered,Bool.and_eq_true] at L R ⊢
  simp only [checkTree,Bool.and_eq_true]
  exact ⟨(scoped_exact _ _).mpr W,⟨⟨T,L.2⟩,R.2⟩⟩

/-- Keep the exact split skeleton, but generate an independent rational
    Farkas leaf for the actual ambient constraints at each leaf. -/
def recertifyPure (large : ℕ) (C : ℕ→List (Term ℕ)) :
    List Row→Proof→Option Proof
  | rows,.close _ => completeProducer ⟨large,rows⟩
  | rows,.split ts k l r => do
    let us := liftTerms C ts
    if us.all (fun t=>decide (t.1<large)) then
      let p ← recertifyPure large C (low us k::rows) l
      let q ← recertifyPure large C (high us k::rows) r
      pure (.split us k p q)
    else none
  | _,_ => none

theorem recertify_sound (large : ℕ) (C : ℕ→List (Term ℕ)) (rows : List Row)
    (W : wellScoped large rows) (p q : Proof) (E : recertifyPure large C rows p=some q) :
    checkNumbered ⟨large,rows⟩ q=true ∧
      purePlanarTree q=true ∧ proofShape q=proofShape p := by
  induction p generalizing rows q with
  | close u =>
    have V := completeProducer_sound ⟨large,rows⟩ W q E
    obtain ⟨_,rfl⟩ := producer_is_close _ _ E
    exact ⟨V,rfl,rfl⟩
  | point bad pins => contradiction
  | cut us d p ih => contradiction
  | split ts k l r ihl ihr =>
    unfold recertifyPure at E
    dsimp only at E
    split at E
    · rename_i S
      let us := liftTerms C ts
      have T : ∀ t∈us,t.1<large := fun t R=>of_decide_eq_true (List.all_eq_true.mp S t R)
      have LScope := scoped_left ⟨large,rows⟩ us k W T
      have RScope := scoped_right ⟨large,rows⟩ us k W T
      cases L : recertifyPure large C (low us k::rows) l with
      | none => simp [us,L] at E
      | some p =>
        cases R : recertifyPure large C (high us k::rows) r with
        | none => simp [us,L,R] at E
        | some p' =>
          have H : Proof.split us k p p'=q := by simpa [us,L,R] using E
          subst q
          obtain ⟨X,A,U⟩ := ihl _ LScope _ L
          obtain ⟨Y,B,V⟩ := ihr _ RScope _ R
          exact ⟨checked_pure_split large rows us k p p' W T X Y,
            by simp [purePlanarTree,A,B],by simp [proofShape,U,V]⟩
    · contradiction

theorem recertify_total (small large : ℕ) (C : ℕ→List (Term ℕ))
    (S : ColumnMap small large C) (source dest : List Row)
    (W : wellScoped small source) (U : wellScoped large dest)
    (M : RationalMap C source dest) (p : Proof)
    (P : purePlanarTree p=true) (K : checkNumbered ⟨small,source⟩ p=true) :
    ∃ q,recertifyPure large C dest p=some q := by
  induction p generalizing source dest with
  | close use =>
    have N := (rational_no_iff_close ⟨small,source⟩ W).mpr ⟨use,K⟩
    have E : ¬RationalFeasible dest := fun ⟨x,X⟩=>N ⟨_,M x X⟩
    exact (completeProducer_exact ⟨large,dest⟩ U).mpr E
  | point bad pins => contradiction
  | cut us d p ih => contradiction
  | split ts k l r ihl ihr =>
    simp only [checkNumbered,checkTree,Bool.and_eq_true] at K
    simp only [purePlanarTree,Bool.and_eq_true] at P
    have T : ∀ t∈ts,t.1<small := fun t E=>of_decide_eq_true (List.all_eq_true.mp K.2.1.1 t E)
    let us := liftTerms C ts
    have Q : ∀ t∈us,t.1<large := liftTerms_scope C ts T S
    have QA : us.all (fun t=>decide (t.1<large))=true :=
      List.all_eq_true.mpr (fun t E=>decide_eq_true (Q t E))
    have L := scoped_left ⟨small,source⟩ ts k W T
    have R := scoped_right ⟨small,source⟩ ts k W T
    have LD := scoped_left ⟨large,dest⟩ us k U Q
    have RD := scoped_right ⟨large,dest⟩ us k U Q
    have CK (w : ℕ) (rows : List Row) (q : Proof)
        (S' : wellScoped w rows) (F : checkTree w rows q=true) :
        checkNumbered ⟨w,rows⟩ q=true := by
      simp only [checkNumbered,Bool.and_eq_true]
      exact ⟨(scoped_exact _ _).mpr S',F⟩
    obtain ⟨q,X⟩ := ihl _ _ L LD (map_low C M ts k) P.1 (CK _ _ _ L K.2.1.2)
    obtain ⟨q',Y⟩ := ihr _ _ R RD (map_high C M ts k) P.2 (CK _ _ _ R K.2.2)
    change recertifyPure large C (low us k::dest) l=some q at X
    change recertifyPure large C (high us k::dest) r=some q' at Y
    dsimp [us] at X Y QA
    exact ⟨.split us k q q',by simp [recertifyPure,us,QA,X,Y]⟩

#print axioms recertify_sound
#print axioms recertify_total
end BurningVerified.Symbolic.Refute.Transport
