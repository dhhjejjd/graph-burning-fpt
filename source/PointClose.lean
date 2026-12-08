import FourierClose

set_option maxHeartbeats 1400000
namespace BurningVerified.Symbolic.Refute

def pinUse (pins : List Pin) (t : Term ℕ) : Option Use :=
  (pins[t.1]?).map (fun p => if 0≤t.2 then (p.lower,t.2.toNat) else (p.upper,(-t.2).toNat))

theorem pinUse_exact (rs : List Row) (ps : List Pin) (t : Term ℕ)
    (P : pinOK rs ps t.1=true) :
    ∃ j k r, pinUse ps t=some (j,k) ∧ rs[j]?=some r ∧
      (k:ℤ)*r.rhs= -(t.2*pinsValue ps t.1) ∧
      ∀ v, (k:ℤ)*dot v r.terms= -(t.2*v t.1) := by
  obtain ⟨p,S,L,U⟩ := (pinOK_exact rs ps t.1).mp P
  have E : pinsValue ps t.1=p.value := by simp [pinsValue,S]
  by_cases H : 0≤t.2
  · refine ⟨p.lower,t.2.toNat,lowerRow t.1 p.value,by simp [pinUse,S,H],L,?_,?_⟩
    · simp [E,lowerRow,Int.toNat_of_nonneg H]
    · intro v
      simp [lowerRow,dot,Int.toNat_of_nonneg H]
  · refine ⟨p.upper,(-t.2).toNat,upperRow t.1 p.value,by simp [pinUse,S,H],U,?_,?_⟩
    · simp [E,upperRow,Int.toNat_of_nonneg (by omega : 0≤ -t.2)]
    · intro v
      simp [upperRow,dot,Int.toNat_of_nonneg (by omega : 0≤ -t.2)]

theorem pinUses_exact (rs : List Row) (ps : List Pin) (ts : List (Term ℕ))
    (P : ∀ t∈ts,pinOK rs ps t.1=true) :
    ∃ us r, ts.mapM (pinUse ps)=some us ∧ combine rs us=some r ∧
      r.rhs= -(dot (pinsValue ps) ts) ∧ ∀ v,dot v r.terms= -(dot v ts) := by
  induction ts with
  | nil => exact ⟨[],⟨[],0⟩,rfl,rfl,by simp [dot],fun v=>by simp [dot]⟩
  | cons t ts ih =>
    obtain ⟨j,k,r,Q,R,A,B⟩ := pinUse_exact rs ps t (P t (by simp))
    obtain ⟨us,c,U,C,D,E⟩ := ih (fun a A => P a (List.mem_cons_of_mem _ A))
    refine ⟨(j,k)::us,plusScaled k r c,?_,by simp [combine,R,C],?_,?_⟩
    · simp [List.mapM_cons,Q,U]
    · change (k:ℤ)*r.rhs+c.rhs= -(t.2*pinsValue ps t.1+dot (pinsValue ps) ts)
      rw [A,D]
      ring
    · intro v
      change dot v (scale k r.terms++c.terms)= -(t.2*v t.1+dot v ts)
      rw [dot_append,dot_scale,B v,E v]
      ring

def closePoint (rs : List Row) (bad : ℕ) (ps : List Pin) : Option (List Use) := do
  let r ← rs[bad]?
  let us ← r.terms.mapM (pinUse ps)
  pure ((bad,1)::us)

theorem closePoint_checked (w : ℕ) (rs : List Row) (bad : ℕ) (ps : List Pin)
    (H : checkPoint w rs bad ps=true) :
    ∃ us, closePoint rs bad ps=some us ∧ checkTree w rs (.close us)=true := by
  unfold checkPoint at H
  cases R : rs[bad]? with
  | none => simp [R] at H
  | some r =>
    simp only [R,Bool.and_eq_true] at H
    obtain ⟨us,c,U,C,D,E⟩ := pinUses_exact rs ps r.terms (fun t T =>
      List.all_eq_true.mp H.1.1.2 _ (List.mem_range.mpr
        (of_decide_eq_true (List.all_eq_true.mp H.1.2 t T))))
    have S : closes (plusScaled 1 r c)=true := by
      apply Fourier.closes_of_constant
      · intro v
        change dot v (scale 1 r.terms++c.terms)=0
        rw [dot_append,dot_scale,E v]
        ring
      · have J : r.rhs<dot (pinsValue ps) r.terms := of_decide_eq_true H.2
        change (1:ℤ)*r.rhs+c.rhs<0
        rw [one_mul,D]
        omega
    exact ⟨(bad,1)::us,by simp [closePoint,R,U],by simp [checkTree,combine,R,C,S]⟩

def Proof.pointFree : Proof→Bool
  | .close _ => true
  | .point _ _ => false
  | .cut _ _ p => p.pointFree
  | .split _ _ l r => l.pointFree && r.pointFree

def normalizePoints (rs : List Row) : Proof→Option Proof
  | .close us => some (.close us)
  | .point bad pins => (closePoint rs bad pins).map Proof.close
  | .cut us k after => do
    let z ← (combine rs us).bind (roundRow k)
    let p ← normalizePoints (z::rs) after
    pure (.cut us k p)
  | .split ts b lo hi => do
    let l ← normalizePoints (low ts b::rs) lo
    let h ← normalizePoints (high ts b::rs) hi
    pure (.split ts b l h)

theorem normalizePoints_checked (w : ℕ) (rs : List Row) (p : Proof)
    (P : checkTree w rs p=true) :
    ∃ q, normalizePoints rs p=some q ∧ q.pointFree=true ∧ checkTree w rs q=true := by
  induction p generalizing rs with
  | close us => exact ⟨.close us,rfl,rfl,P⟩
  | point bad ps =>
    obtain ⟨us,E,H⟩ := closePoint_checked w rs bad ps P
    exact ⟨.close us,by simp [normalizePoints,E],rfl,H⟩
  | cut us k after ih =>
    cases E : (combine rs us).bind (roundRow k) with
    | none => simp [checkTree,E] at P
    | some z =>
      obtain ⟨q,Q,F,H⟩ := ih (z::rs) (by simpa [checkTree,E] using P)
      exact ⟨.cut us k q,by simp [normalizePoints,E,Q],F,by simp [checkTree,E,H]⟩
  | split ts b lo hi ihl ihh =>
    simp only [checkTree,Bool.and_eq_true] at P
    obtain ⟨a,A,F,L⟩ := ihl _ P.1.2
    obtain ⟨c,C,G,H⟩ := ihh _ P.2
    exact ⟨.split ts b a c,by simp [normalizePoints,A,C],
      by simp [Proof.pointFree,F,G],by simp [checkTree,P.1.1,L,H]⟩

#print axioms closePoint_checked
#print axioms normalizePoints_checked
end BurningVerified.Symbolic.Refute
