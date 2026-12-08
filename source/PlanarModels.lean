import PlanarProposer
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.Refute.Planar
open Fourier Transport _root_.BurningVerified.Symbolic.Refute.Lattice

theorem fits_zero (base : List Row) (W : wellScoped 1 base) : Fits [0] base := by
  intro r R t T
  have I := W r R t T
  simp [show t.1=0 by omega]

theorem scalar_model_from_band (base : List Row) (W : wellScoped 1 base) (k : ℤ)
    (H : (scalarBand 0 base).Contains (k:ℚ)) :
    check ⟨1,base⟩ [k]=true := by
  have V : System (fun j=>(modelVal [k] j:ℚ)) base :=
    (scalarBand_exact _ _ (fits_zero base W) _).mp (by simpa [modelVal] using H)
  refine (check_iff _ _).mpr ⟨rfl,?_⟩
  intro r R
  have J := V r R
  unfold Holds at J
  rw [Transport.lin_int] at J
  change dot (modelVal [k]) r.terms≤r.rhs
  exact_mod_cast J

theorem oneSliceModel_complete (base : List Row) (W : wellScoped 2 base)
    (G : BoundedRelaxation ⟨2,base⟩) (a : Fin 2→ℤ) (A : divisor a=1)
    (k : ℤ) (xs : List ℤ) (H : check ⟨2,activeRows a k base⟩ xs=true) :
    ∃ ys,oneSliceModel a base k=some ys := by
  let rows := activeRows a k base
  let C := childSystem a k rows
  let B := scalarBand 0 C.rows
  have RS : wellScoped 2 rows := addScopedRow (addScopedRow W _ (before_scope a k)) _ (dense_scope a)
  have CB : BoundedRelaxation C := child_bounded a k rows RS
    (BoundedRelaxation.push (A:=⟨2,base⟩) (B:=⟨2,rows⟩) rfl
      (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R)) G)
  have CS : wellScoped 1 C.rows := childSystem_scoped _ _ _
  have CP := projectModel_checked a k 0 1 rows A RS (activeSigns a k base) xs H
  let j := modelVal (projectModel a xs) 0
  have V : B.Contains (j:ℚ) :=
    (scalarBand_exact 0 C.rows (fits_zero _ CS) _).mpr (check_rational_model C _ CP)
  obtain ⟨b,_,BB⟩ := CB
  have X (z : ℚ) (Z : B.Contains z) : |z|≤b :=
    BB (fun _=>z) ((scalarBand_exact _ _ (fits_zero _ CS) _).mp Z) 0 (show 0<1 by decide)
  obtain ⟨lo,hi,E⟩ := RationalBand.bounded_endpoints B b X ⟨j,V⟩
  have N : B.empty=false := by
    cases Q : B.empty with
    | false => rfl
    | true => exact (((RationalBand.empty_exact B).mp Q) ⟨j,V⟩).elim
  have J := B.finiteLevels_exact lo hi E (B.consistent N)
  have L : lo≤hi := ((J j).mp V).1.trans ((J j).mp V).2
  have K : check C [lo]=true := scalar_model_from_band C.rows CS lo ((J lo).mpr ⟨le_rfl,L⟩)
  have M : check ⟨2,base⟩ (recoverModel a k [lo])=true :=
    restrict_integer (fun r R=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ R))
      (recoverModel_checked a k rows RS _ K)
  refine ⟨recoverModel a k [lo],?_⟩
  change (scalarBand 0 C.rows).finiteLevels=some (lo,hi) at E
  change (scalarBand 0 C.rows).empty=false at N
  simp [oneSliceModel,show childSystem a k (activeRows a k base)=C from rfl,E,N,L,K,M]

theorem sliceModels_complete (base : List Row) (W : wellScoped 2 base)
    (G : BoundedRelaxation ⟨2,base⟩) (a : Fin 2→ℤ) (A : divisor a=1)
    (lo hi : ℤ) (E : (normalBand base a).finiteLevels=some (lo,hi))
    (Q : windowCount lo hi≤14)
    (xs : List ℤ) (H : check ⟨2,base⟩ xs=true) :
    ∃ ys,sliceModels a base=some ys := by
  let k := level a xs
  let D := normalBand base a
  have F : RationalFeasible base := ⟨_,check_rational_model ⟨2,base⟩ xs H⟩
  have N : D.empty=false := normalBand_nonempty a base W F
  have K := (directionBand_levels ⟨2,base⟩ (denseTerms a) W (dense_scope a) N lo hi k E).mp
    ⟨_,check_rational_model ⟨2,base⟩ xs H,Transport.lin_int _ _⟩
  have X := (check_active a k base xs).mpr ⟨H,rfl⟩
  obtain ⟨ys,Y⟩ := oneSliceModel_complete base W G a A k xs X
  let i := (k-lo).toNat
  have I : (i:ℤ)=k-lo := Int.toNat_of_nonneg (by omega)
  have J : lo+(i:ℤ)=k := by omega
  have C := windowCount_end lo hi (by omega)
  have T : i<windowCount lo hi := by omega
  cases R : (List.range (windowCount lo hi)).findSome? (fun i : ℕ=>oneSliceModel a base (lo+(i:ℤ))) with
  | none =>
    have L := (List.findSome?_eq_none_iff.mp R) i (List.mem_range.mpr T)
    rw [J,Y] at L
    contradiction
  | some zs =>
    exact ⟨zs,by simp [sliceModels,E,Q,R]⟩

theorem proposeSplit_pure (A : Numbered) (ts : List (Term ℕ)) (j : ℤ) (p : Proof)
    (H : proposeSplit A ts j=some p) : purePlanarTree p=true := by
  unfold proposeSplit at H
  split at H
  · cases E : completeProducer (leftSystem A ts j) with
    | none => simp [E] at H
    | some q =>
      cases F : completeProducer (rightSystem A ts j) with
      | none => simp [E,F] at H
      | some r =>
        have Q : p=Proof.split ts j q r := by simpa [E,F,eq_comm] using H
        obtain ⟨ql,rfl⟩ := producer_is_close _ _ E
        obtain ⟨rl,rfl⟩ := producer_is_close _ _ F
        subst p
        rfl
  · contradiction

theorem firstSplit_pure (A : Numbered) (ts : List (Term ℕ)) (js : List ℤ) (p : Proof)
    (H : firstSplit A ts js=some p) : purePlanarTree p=true := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    cases K : proposeSplit A ts j with
    | none => exact ih (by simpa [firstSplit,K] using H)
    | some q =>
      have J : q=p := by simpa [firstSplit,K] using H
      exact J ▸ proposeSplit_pure A ts j q K

theorem planeSlice_pure (a : Fin 2→ℤ) (k : ℤ) (base : List Row) (p : Proof)
    (H : planeSliceProof a k base=some p) : purePlanarTree p=true := by
  unfold planeSliceProof at H
  dsimp only at H
  cases E : completeProducer ⟨2,activeRows a k base⟩ with
  | none =>
    have S : proposeDirection ⟨2,activeRows a k base⟩ (chart a 0)=some p := by simpa [E] using H
    exact firstSplit_pure _ _ _ _ S
  | some q =>
    have J : q=p := by simpa [E] using H
    subst p
    obtain ⟨u,rfl⟩ := producer_is_close _ _ E
    rfl

theorem planeInside_pure (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (p : Proof) (H : planeInside a base lo s=some p) : purePlanarTree p=true := by
  induction s generalizing base lo p with
  | zero =>
    obtain ⟨u,rfl⟩ := producer_is_close _ _ H
    rfl
  | succ s ih =>
    unfold planeInside at H
    cases L : planeSliceProof a lo base with
    | none => simp [L] at H
    | some l =>
      cases R : planeInside a (before a lo::base) (lo+1) s with
      | none => simp [L,R] at H
      | some r =>
        have J : Proof.split (denseTerms a) lo l r=p := by simpa [L,R] using H
        subst p
        simp [purePlanarTree,planeSlice_pure _ _ _ _ L,ih _ _ _ R]

theorem planeWindow_pure (a : Fin 2→ℤ) (base : List Row) (lo : ℤ) (s : ℕ)
    (p : Proof) (H : planeWindow a base lo s=some p) : purePlanarTree p=true := by
  unfold planeWindow at H
  cases L : completeProducer ⟨2,low (denseTerms a) (lo-1)::base⟩ with
  | none => simp [L] at H
  | some p1 =>
    cases R : planeInside a base lo s with
    | none => simp [L,R] at H
    | some p2 =>
      have J : Proof.split (denseTerms a) (lo-1) p1 p2=p := by simpa [L,R] using H
      subst p
      obtain ⟨u,rfl⟩ := producer_is_close _ _ L
      simp [purePlanarTree,planeInside_pure _ _ _ _ _ R]

theorem planarWithDirection_pure (a : Fin 2→ℤ) (base : List Row) (p : Proof)
    (H : planarWithDirection a base=some p) : purePlanarTree p=true := by
  unfold planarWithDirection at H
  split at H
  · dsimp only at H
    split at H
    · obtain ⟨u,rfl⟩ := producer_is_close _ _ H
      rfl
    · split at H
      · contradiction
      · split at H
        · exact planeWindow_pure _ _ _ _ _ H
        · contradiction
  · contradiction

#print axioms sliceModels_complete
#print axioms planarWithDirection_pure
end BurningVerified.Symbolic.Refute.Planar
