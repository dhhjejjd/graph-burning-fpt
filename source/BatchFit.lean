import OddStreams
import Mathlib.Data.Nat.Sqrt

namespace BurningOrdinary.Batch

/-- An interval of actual radii, with an exclusive top endpoint. -/
structure Run where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def squareMass (r : Run) : ℕ := r.hi^2-r.lo^2

def descending (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (a+n)::descending a n

def Run.expand (r : Run) : List ℕ := descending r.lo (r.hi-r.lo)

theorem descending_split (a n k : ℕ) :
    descending a (n+k)=descending (a+n) k ++ descending a n := by
  induction k with
  | zero => simp [descending]
  | succ k ih => simp [descending,Nat.add_assoc,ih]

theorem expand_split (a c h : ℕ) (A : a≤c) (C : c≤h) :
    (Run.mk a h).expand=(Run.mk c h).expand ++ (Run.mk a c).expand := by
  have E : (h-a)=(c-a)+(h-c) := by omega
  have F : a+(c-a)=c := by omega
  simpa [Run.expand,E,F] using (descending_split a (c-a) (h-c))

theorem descending_mem (a n x : ℕ) :
    x∈descending a n ↔ a≤x ∧ x<a+n := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    simp only [descending,List.mem_cons,ih]
    omega

theorem expand_mem (r : Run) (x : ℕ) :
    x∈r.expand ↔ r.lo≤x ∧ x<r.hi := by
  rw [Run.expand,descending_mem]
  omega

theorem expand_empty (a h : ℕ) (E : h≤a) : (Run.mk a h).expand=[] := by
  simp [Run.expand,Nat.sub_eq_zero_of_le E,descending]

theorem descending_mass_add (a n : ℕ) : mass odd (descending a n)+a^2=(a+n)^2 := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    simp only [descending,mass_cons]
    rw [add_assoc,ih]
    unfold odd
    ring

theorem expand_mass (r : Run) : mass odd r.expand=squareMass r := by
  by_cases H : r.lo≤r.hi
  · have T := descending_mass_add r.lo (r.hi-r.lo)
    rw [Nat.add_sub_of_le H] at T
    exact (Nat.eq_sub_of_add_eq T)
  · have C : r.hi≤r.lo := by omega
    rw [Run.expand,Nat.sub_eq_zero_of_le C]
    simp [descending,squareMass,Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left C 2)]

def atCap (bs : List ℕ) (i : ℕ) : ℕ := bs[i]?.getD 0

def subAt (i d : ℕ) : List ℕ → List ℕ
  | [] => []
  | b::bs => match i with
    | 0 => (b-d)::bs
    | j+1 => b::subAt j d bs

@[simp] theorem subAt_len (bs : List ℕ) (i d : ℕ) :
    (subAt i d bs).length=bs.length := by
  induction bs generalizing i with
  | nil => simp [subAt]
  | cons b bs ih => cases i <;> simp [subAt,ih]

theorem atCap_subAt (bs : List ℕ) (i j d : ℕ) :
    atCap (subAt i d bs) j = if i=j then atCap bs j-d else atCap bs j := by
  induction bs generalizing i j with
  | nil => simp [subAt,atCap]
  | cons b bs ih =>
    cases i <;> cases j <;> simp [subAt,atCap]
    exact ih _ _

theorem subAt_add (bs : List ℕ) (i d e : ℕ) :
    subAt i e (subAt i d bs)=subAt i (d+e) bs := by
  induction bs generalizing i with
  | nil => simp [subAt]
  | cons b bs ih => cases i <;> simp [subAt,Nat.sub_sub,ih]

@[simp] theorem subAt_zero (bs : List ℕ) (i : ℕ) :
    subAt i 0 bs=bs := by
  induction bs generalizing i with
  | nil => simp [subAt]
  | cons b bs ih => cases i <;> simp [subAt,ih]

theorem debit_out (bs : List ℕ) (w i : ℕ) (cs : List ℕ)
    (E : debit w bs=some (i,cs)) :
    i<bs.length ∧ w≤atCap bs i ∧ (∀ j<i, atCap bs j<w) ∧ cs=subAt i w bs := by
  have D := debit_sound w bs E
  clear E
  induction D with
  | here h =>
    exact ⟨by simp,by simpa [atCap] using h,by omega,rfl⟩
  | there h rec ih =>
    obtain ⟨L,B,P,Q⟩ := ih
    refine ⟨by simp; omega,by simpa [atCap] using B,?_,by simp [subAt,Q]⟩
    intro j J
    cases j with
    | zero => exact h
    | succ j => exact P j (by omega)

theorem debit_in (bs : List ℕ) (w i : ℕ) (L : i<bs.length)
    (B : w≤atCap bs i) (E : ∀ j<i, atCap bs j<w) :
    debit w bs=some (i,subAt i w bs) := by
  induction bs generalizing i with
  | nil => simp at L
  | cons b bs ih =>
    cases i with
    | zero => simpa [debit,subAt,atCap] using (if_pos (show w≤b from B) :
      (if w≤b then some (0,(b-w)::bs) else (debit w bs).map (fun (i,cs) => (i+1,b::cs)))=_)
    | succ i =>
      have G : ¬w≤b := Nat.not_le_of_lt (E 0 (by omega))
      have H : ∀ j<i, atCap bs j<w := fun j J => E (j+1) (by omega)
      simp [debit,subAt,G,ih i (by simp at L; omega) B H]

def earlierMax (bs : List ℕ) (i : ℕ) : ℕ := (bs.take i).foldr max 0

theorem earlierMax_lt (bs : List ℕ) (i w : ℕ) (W : 0<w) :
    earlierMax bs i<w ↔ ∀ j<i,atCap bs j<w := by
  induction bs generalizing i with
  | nil => simp [earlierMax,atCap,W]
  | cons b bs ih =>
    cases i with
    | zero => simp [earlierMax,W]
    | succ i =>
      change max b (earlierMax bs i)<w ↔ _
      rw [max_lt_iff,ih]
      constructor
      · rintro ⟨B,H⟩ j J
        cases j with
        | zero => exact B
        | succ j => exact H j (by omega)
      · intro H
        exact ⟨H 0 (by omega),fun j J => H (j+1) (by omega)⟩

def ceilRoot (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  if s^2=n then s else s+1

theorem ceilRoot_iff (n a : ℕ) : ceilRoot n≤a ↔ n≤a^2 := by
  unfold ceilRoot
  by_cases E : (Nat.sqrt n)^2=n
  · simp only [if_pos E]
    constructor
    · intro H
      rw [← E]
      exact Nat.pow_le_pow_left H _
    · intro H
      by_contra! L
      have K : a^2 < (Nat.sqrt n)^2 := Nat.pow_lt_pow_left L (by decide)
      omega
  · simp only [if_neg E,Nat.succ_le_iff]
    rw [Nat.sqrt_lt']
    constructor
    · exact le_of_lt
    · intro Q
      rcases lt_or_eq_of_le Q with H|H
      · exact H
      · exfalso
        apply E
        have SQ : Nat.sqrt (a^2)=a := by
          apply Nat.le_antisymm
          · by_contra! U
            have V : a^2 < (Nat.sqrt (a^2))^2 := Nat.pow_lt_pow_left U (by decide)
            exact (not_lt_of_ge (Nat.sqrt_le' _)) V
          · exact (Nat.le_sqrt').mpr le_rfl
        rw [H,SQ]

def firstLower (lo hi prior cap : ℕ) : ℕ :=
  max lo (max ((prior+1)/2) (ceilRoot (hi^2-cap)))

/-- Exact admissible bottom endpoint, including the strict priority test. -/
theorem firstLower_iff (lo hi prior cap a : ℕ) :
    firstLower lo hi prior cap ≤ a ↔ lo≤a ∧ prior<odd a ∧ hi^2-a^2≤cap := by
  simp only [firstLower,max_le_iff,ceilRoot_iff,odd]
  omega

structure Lot where
  run : Run
  owner : ℕ
  deriving DecidableEq, Repr

def Lot.expand (l : Lot) : List (ℕ×ℕ) :=
  l.run.expand.map (fun r => (r,l.owner))

/-- Provisionally choose the owner from the first item. The whole
    batch is charged once using the exact square difference. -/
def next (r : Run) (bs : List ℕ) : Option (Lot × List ℕ) :=
  if r.lo<r.hi then do
    let result ← debit (odd (r.hi-1)) bs
    let i := result.1
    let a := firstLower r.lo r.hi (earlierMax bs i) (atCap bs i)
    let b : Run := ⟨a,r.hi⟩
    pure (⟨b,i⟩,subAt i (squareMass b) bs)
  else none

theorem largeGroups_append {α : Type*} (w : α → ℕ) (xs ys : List α) (bs : List ℕ) :
    largeGroups w (xs++ys) bs =
      (largeGroups w xs bs).bind (fun (p,ds) =>
        (largeGroups w ys ds).map (fun (q,cs) => (p++q,cs))) := by
  induction xs generalizing bs with
  | nil => cases largeGroups w ys bs <;> simp [largeGroups]
  | cons x xs ih =>
    cases E : debit (w x) bs with
    | none => simp [largeGroups,E]
    | some ds =>
      obtain ⟨i,ds⟩ := ds
      cases Q : largeGroups w xs ds with
      | none => simp [largeGroups,E,ih,Q]
      | some p =>
        obtain ⟨ps,cs⟩ := p
        cases V : largeGroups w ys cs <;> simp [largeGroups,E,ih,Q,V]


theorem large_same (xs : List ℕ) (bs : List ℕ) (i : ℕ)
    (L : i<bs.length) (P : mass odd xs≤atCap bs i)
    (E : ∀ x∈xs, ∀ j<i,atCap bs j<odd x) :
    largeGroups odd xs bs=some (xs.map (fun r => (r,i)),subAt i (mass odd xs) bs) := by
  induction xs generalizing bs with
  | nil => simp [largeGroups]
  | cons x xs ih =>
    have D := debit_in bs (odd x) i L (by simp at P; omega) (E x (by simp))
    let cs := subAt i (odd x) bs
    have CS : atCap cs i=atCap bs i-odd x := by simp [cs,atCap_subAt]
    have C (j : ℕ) (J : j<i) : atCap cs j=atCap bs j := by
      simp [cs,atCap_subAt,ne_of_gt J]
    have H := ih cs (by simpa [cs] using L) (by rw [CS]; simp at P; omega)
      (fun r M j J => by rw [C j J]; exact E r (List.mem_cons_of_mem _ M) j J)
    change debit (odd x) bs=some (i,cs) at D
    simp [largeGroups,D,H,cs,subAt_add]

theorem next_spec (r : Run) (bs : List ℕ) (p : Lot) (cs : List ℕ)
    (E : next r bs=some (p,cs)) :
    r.lo≤p.run.lo ∧ p.run.lo<r.hi ∧ p.run.hi=r.hi ∧
    p.owner<bs.length ∧
    cs=subAt p.owner (squareMass p.run) bs ∧ squareMass p.run≤atCap bs p.owner ∧
    largeGroups odd p.run.expand bs=some (p.expand,cs) ∧
    (∀ a, r.lo≤a → a<p.run.lo →
      ¬(earlierMax bs p.owner<odd a ∧ r.hi^2-a^2≤atCap bs p.owner)) := by
  unfold next at E
  split at E
  · rename_i more
    cases D : debit (odd (r.hi-1)) bs with
    | none => simp [D] at E
    | some v =>
      obtain ⟨i,tail⟩ := v
      let a := firstLower r.lo r.hi (earlierMax bs i) (atCap bs i)
      let b : Run := ⟨a,r.hi⟩
      obtain ⟨L,F,S,_⟩ := debit_out bs _ _ _ D
      have En : earlierMax bs i < odd (r.hi-1) :=
        (earlierMax_lt bs i _ (by simp [odd])).mpr S
      have wi : r.hi^2-(r.hi-1)^2=odd (r.hi-1) := by
        have EQ : r.hi = r.hi-1+1 := by omega
        have X : r.hi^2=(r.hi-1)^2+odd (r.hi-1) := by
          conv_lhs => rw [EQ]
          unfold odd
          ring
        omega
      have A0 : a≤r.hi-1 := (firstLower_iff _ _ _ _ _).mpr ⟨by omega,En,by rwa [wi]⟩
      have ⟨A,I,B⟩ := (firstLower_iff _ _ _ _ _).mp (le_refl a)
      have T : (⟨b,i⟩,subAt i (squareMass b) bs)=(p,cs) := by
        simpa [D,b,a] using E
      obtain ⟨Q1,Q2⟩ := Prod.mk.inj T
      subst p
      subst cs
      have LB : squareMass b≤atCap bs i := B
      refine ⟨A,by change a<r.hi; omega,rfl,L,rfl,LB,?_,?_⟩
      · have E1 (x : ℕ) (X : x∈b.expand) (j : ℕ) (J : j<i) : atCap bs j < odd x := by
          have M : a≤x := ((expand_mem b x).mp X).1
          have P : atCap bs j < odd a :=
            (earlierMax_lt bs i _ (by simp [odd])).mp I j J
          exact P.trans_le (by unfold odd; omega)
        have G := large_same b.expand bs i L (by rwa [expand_mass]) E1
        simpa [Lot.expand,expand_mass] using G
      · intro x X Z Q
        have H := (firstLower_iff _ _ _ _ _).mpr ⟨X,Q.1,Q.2⟩
        change a≤x at H
        exact (not_le_of_gt Z) H
  · contradiction

theorem next_none (r : Run) (bs : List ℕ) (H : r.lo<r.hi)
    (N : next r bs=none) : debit (odd (r.hi-1)) bs=none := by
  cases E : debit (odd (r.hi-1)) bs <;> simp [next,H,E] at N ⊢

#print axioms firstLower_iff
#print axioms next_spec
end BurningOrdinary.Batch
