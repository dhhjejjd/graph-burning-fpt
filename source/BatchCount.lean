import BatchRuns
import Mathlib.Data.Nat.Log

namespace BurningOrdinary.Batch

theorem next_head (r : Run) (bs : List ℕ) (p : Lot) (cs : List ℕ)
    (E : next r bs=some (p,cs)) :
    odd (r.hi-1)≤atCap bs p.owner ∧ (∀ j<p.owner,atCap bs j<odd (r.hi-1)) := by
  have W := next_spec r bs p cs E
  have N : r.lo<r.hi := W.1.trans_lt W.2.1
  unfold next at E
  rw [if_pos N] at E
  cases D : debit (odd (r.hi-1)) bs with
  | none => simp [D] at E
  | some x =>
    obtain ⟨i,ds⟩ := x
    obtain ⟨_,A,B,_⟩ := debit_out bs _ i ds D
    simp [D] at E
    obtain ⟨Q,_⟩ := E
    rw [← Q]
    exact ⟨A,B⟩

theorem square_succ (a : ℕ) : (a+1)^2=a^2+odd a := by
  unfold odd
  ring

/-- Unless a run ends, either the current bin more than halves, or priority
    strictly improves at the very next batch. -/
theorem next_dichotomy (r : Run) (bs cs ds : List ℕ) (p q : Lot)
    (E : next r bs=some (p,cs))
    (F : next ⟨r.lo,p.run.lo⟩ cs=some (q,ds)) :
    2*atCap cs p.owner<atCap bs p.owner ∨ q.owner<p.owner := by
  obtain ⟨_,B,T,_,C,P,_,M⟩ := next_spec r bs p cs E
  obtain ⟨L,U,_,_,_,_,_,_⟩ := next_spec ⟨r.lo,p.run.lo⟩ cs q ds F
  obtain ⟨_,H⟩ := next_head _ _ _ _ F
  let a := p.run.lo
  let w := odd (a-1)
  have La : r.lo<a := L.trans_lt U
  have Y : atCap cs p.owner=atCap bs p.owner-squareMass p.run := by
    rw [C,atCap_subAt,if_pos rfl]
  have V : squareMass p.run=r.hi^2-a^2 := by simp [squareMass,T,a]
  have G : odd a≤squareMass p.run := by
    have X : (a+1)^2≤r.hi^2 := Nat.pow_le_pow_left B 2
    rw [square_succ] at X
    rw [V]
    omega
  by_cases K : w≤atCap cs p.owner
  · right
    by_contra! Z
    have Q : q.owner=p.owner := by
      by_contra! I
      have JJ := H p.owner (by omega)
      change atCap cs p.owner<w at JJ
      omega
    have QH (j : ℕ) (J : j<p.owner) : atCap bs j<w := by
      have HL := H j (Q ▸ J)
      change atCap cs j<w at HL
      rwa [C,atCap_subAt,if_neg (Nat.ne_of_gt J)] at HL
    have SQ : a^2 = (a-1)^2+w := by
      have W : a=(a-1)+1 := by omega
      conv_lhs => rw [W]
      exact square_succ (a-1)
    apply M (a-1) (by omega) (by omega)
    refine ⟨(earlierMax_lt bs p.owner w (by simp [w,odd])).mpr QH,?_⟩
    omega
  · left
    have W : w<odd a := by unfold w odd; omega
    omega


def logCredit (s : ℕ) : ℕ := Nat.log 2 (s+1)
def credit (bs : List ℕ) : ℕ := (bs.map logCredit).sum

theorem logCredit_monotone : Monotone logCredit :=
  fun _ _ h => Nat.log_mono_right (by omega)

theorem logCredit_half {old new : ℕ} (H : 2*new<old) :
    logCredit new<logCredit old := by
  have Hm := Nat.log_mono_right (b:=2) (show (new+1)*2≤old+1 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at Hm
  exact Hm

theorem credit_subAt_le (bs : List ℕ) (i d : ℕ) :
    credit (subAt i d bs)≤credit bs := by
  induction bs generalizing i with
  | nil => simp [subAt]
  | cons b bs ih =>
    cases i with
    | zero =>
      change logCredit (b-d)+credit bs≤logCredit b+credit bs
      exact Nat.add_le_add_right (logCredit_monotone (Nat.sub_le ..)) _
    | succ i =>
      change logCredit b+credit (subAt i d bs)≤logCredit b+credit bs
      exact Nat.add_le_add_left (ih i) _

theorem credit_subAt_lt (bs : List ℕ) (i d : ℕ) (L : i<bs.length)
    (D : 2*atCap (subAt i d bs) i<atCap bs i) :
    credit (subAt i d bs)<credit bs := by
  induction bs generalizing i with
  | nil => simp at L
  | cons b bs ih =>
    cases i with
    | zero =>
      change 2*(b-d)<b at D
      change logCredit (b-d)+credit bs<logCredit b+credit bs
      exact Nat.add_lt_add_right (logCredit_half D) _
    | succ i =>
      change 2*atCap (subAt i d bs) i<atCap bs i at D
      change logCredit b+credit (subAt i d bs)<logCredit b+credit bs
      exact Nat.add_lt_add_left (ih i (by simp at L; omega) D) _

theorem next_credit (r : Run) (bs cs : List ℕ) (p : Lot)
    (E : next r bs=some (p,cs)) : cs.length=bs.length ∧ credit cs≤credit bs := by
  have C := (next_spec r bs p cs E).2.2.2.2.1
  rw [C,subAt_len]
  exact ⟨rfl,credit_subAt_le _ _ _⟩

theorem step_rank (r : Run) (bs cs ds : List ℕ) (p q : Lot)
    (E : next r bs=some (p,cs)) (F : next ⟨r.lo,p.run.lo⟩ cs=some (q,ds)) :
    bs.length*credit cs+q.owner+1 < bs.length*credit bs+p.owner+1 := by
  obtain ⟨_,_,_,P,C,_,_,_⟩ := next_spec r bs p cs E
  obtain ⟨_,_,_,Q,_,_,_,_⟩ := next_spec _ cs q ds F
  obtain ⟨L,A⟩ := next_credit r bs cs p E
  rw [L] at Q
  rcases next_dichotomy r bs cs ds p q E F with H|H
  · have D : credit cs<credit bs := by
      rw [C] at H ⊢
      exact credit_subAt_lt _ _ _ P H
    have K := Nat.mul_le_mul_left bs.length (show credit cs+1≤credit bs by omega)
    rw [Nat.mul_succ] at K
    omega
  · have K := Nat.mul_le_mul_left bs.length A
    omega

set_option maxHeartbeats 1000000 in
theorem runFit_rank (r : Run) (bs ds : List ℕ) (lots : List Lot)
    (E : runFit r bs=some (lots,ds)) :
    ds.length=bs.length ∧
    (∀ p cs, next r bs=some (p,cs) →
      lots.length+bs.length*credit ds≤bs.length*credit bs+p.owner+1) ∧
    lots.length+bs.length*credit ds≤bs.length*credit bs+bs.length := by
  rw [runFit] at E
  by_cases R : r.lo<r.hi
  · simp only [if_pos R] at E
    cases X : next r bs with
    | none => rw [X] at E; contradiction
    | some val =>
      obtain ⟨p,cs⟩ := val
      obtain ⟨A,B,_,P,_,_,_,_⟩ := next_spec r bs p cs X
      have ⟨L,K⟩ := next_credit r bs cs p X
      simp only [X,dif_pos (And.intro A B)] at E
      let t : Run := ⟨r.lo,p.run.lo⟩
      change (runFit t cs).map _=some (lots,ds) at E
      cases Y : runFit t cs with
      | none => simp [Y] at E
      | some v =>
        obtain ⟨qs,final⟩ := v
        rw [Y] at E
        have T := Option.some.inj E
        obtain ⟨EL,ED⟩ := Prod.mk.inj T
        subst lots
        subst ds
        have J : t.hi-t.lo < r.hi-r.lo := by dsimp [t]; omega
        obtain ⟨Len,Exact, _⟩ := runFit_rank t cs final qs Y
        have U : (p::qs).length+bs.length*credit final≤bs.length*credit bs+p.owner+1 := by
          by_cases e : t.lo<t.hi
          · cases V : next t cs with
            | none => rw [runFit,if_pos e,V] at Y; contradiction
            | some z =>
              obtain ⟨q,d⟩ := z
              have Less := step_rank r bs cs d p q X V
              have Ex := Exact q d V
              rw [L] at Ex
              simp only [List.length_cons]
              omega
          · rw [runFit,if_neg e] at Y
            obtain ⟨Z₁,Z₂⟩ := Prod.mk.inj (Option.some.inj Y)
            subst qs
            subst final
            have Key := Nat.mul_le_mul_left bs.length K
            simp
            omega
        refine ⟨Len.trans L,?_,?_⟩
        · intro p' cs' Q
          obtain ⟨EP,_⟩ := Prod.mk.inj (Option.some.inj Q)
          subst p'
          exact U
        · change (p::qs).length+bs.length*credit final≤bs.length*credit bs+bs.length
          omega
  · simp only [if_neg R] at E
    obtain ⟨EL,ED⟩ := Prod.mk.inj (Option.some.inj E)
    subst lots
    subst ds
    exact ⟨rfl,by simp; omega,by simp⟩
termination_by r.hi-r.lo

/-- The startup charge is once per run; credit losses telescope across all
    runs, not separately for each hole. -/
theorem fitRuns_records (rs : List Run) (bs ds : List ℕ) (lots : List Lot)
    (E : fitRuns rs bs=some (lots,ds)) :
    ds.length=bs.length ∧
    lots.length+bs.length*credit ds≤bs.length*credit bs+rs.length*bs.length := by
  induction rs generalizing bs ds lots with
  | nil =>
    obtain ⟨A,B⟩ := Prod.mk.inj (Option.some.inj E)
    subst lots
    subst ds
    simp
  | cons r rs ih =>
    rw [fitRuns] at E
    cases F : runFit r bs with
    | none => simp [F] at E
    | some val =>
      obtain ⟨xs,cs⟩ := val
      cases G : fitRuns rs cs with
      | none => simp [F,G] at E
      | some fin =>
        obtain ⟨ys,final⟩ := fin
        rw [F] at E
        simp only [Bind.bind,Option.bind] at E
        rw [G] at E
        change some (xs++ys,final)=some (lots,ds) at E
        obtain ⟨A,B⟩ := Prod.mk.inj (Option.some.inj E)
        subst lots
        subst ds
        obtain ⟨L,_,Fit1⟩ := runFit_rank r bs cs xs F
        obtain ⟨J,Fit2⟩ := ih cs final ys G
        rw [L] at Fit2
        refine ⟨J.trans L,?_⟩
        simp only [List.length_append,List.length_cons,Nat.succ_mul]
        omega

#print axioms next_dichotomy
#print axioms fitRuns_records

theorem credit_le (bs : List ℕ) (M : ℕ) (B : ∀ x∈bs, x≤M) :
    credit bs≤bs.length*logCredit M := by
  induction bs with
  | nil => simp [credit]
  | cons x xs ih =>
    have A := logCredit_monotone (B x (by simp))
    have J := ih (fun x X => B x (List.mem_cons_of_mem _ X))
    change logCredit x+credit xs≤(xs.length+1)*logCredit M
    rw [Nat.succ_mul]
    omega

theorem fitRuns_bound (rs : List Run) (bs ds : List ℕ) (lots : List Lot)
    (E : fitRuns rs bs=some (lots,ds)) (M : ℕ) (B : ∀ x∈bs,x≤M) :
    lots.length≤bs.length*(rs.length+bs.length*logCredit M) := by
  have H := (fitRuns_records rs bs ds lots E).2
  have V := Nat.mul_le_mul_left bs.length (credit_le bs M B)
  rw [Nat.mul_add, mul_comm bs.length rs.length]
  omega

#print axioms fitRuns_bound

theorem eligibleRecords_bound (H R : Finset ℕ) (a m : ℕ)
    (bs ds : List ℕ) (lots : List Lot)
    (E : fitRuns (eligibleRuns H R a (m-a)) bs=some (lots,ds))
    (B : ∀ x∈bs,x≤m^2) :
    lots.length≤bs.length*(H.card+R.card+1+bs.length*logCredit (m^2)) := by
  apply (fitRuns_bound _ _ _ _ E (m^2) B).trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (eligibleRuns_len H R a (m-a)) _)

#print axioms eligibleRecords_bound
end BurningOrdinary.Batch
