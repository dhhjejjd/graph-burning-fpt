import FastMatrixBase
set_option maxHeartbeats 1800000
open scoped BigOperators

namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList BurningBand

variable {q p m : ℕ}

def enumerate {α : Type*} (values : List α) : (n : ℕ) → List (Fin n→α)
  | 0 => [Fin.elim0]
  | n+1 => values.flatMap fun a => (enumerate values n).map (Fin.cons a)

theorem enumerate_exact {α : Type*} (values : List α) {n : ℕ} (f : Fin n→α) :
    f∈enumerate values n ↔ ∀ i,f i∈values := by
  induction n with
  | zero =>
    have E : f=Fin.elim0 := funext fun i => Fin.elim0 i
    simp [enumerate,E]
  | succ n ih =>
    constructor
    · simp only [enumerate,List.mem_flatMap,List.mem_map]
      rintro ⟨a,A,g,B,rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using A
      · simpa using (ih g).mp B j
    · intro H
      refine List.mem_flatMap.mpr ⟨f 0,H 0, List.mem_map.mpr
        ⟨fun i => f i.succ,(ih _).mpr (fun i => H i.succ),?_⟩⟩
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i

def options (hasOpen : Bool) (cap : ℕ) : List (Option ℕ) :=
  (if hasOpen then [none] else []) ++ (List.range cap).map some

theorem options_exact (openFlag : Bool) (cap : ℕ) (x : Option ℕ) :
    x∈options openFlag cap ↔
      match x with | none => openFlag=true | some n => n<cap := by
  cases openFlag <;> cases x <;> simp [options]

def minSet (x : Linear ι) (k : ℕ) (v : Option ℕ) : List (Guard ι) :=
  match v with
  | none => [(.lit k,x)]
  | some n => eqLit x n

theorem minSet_exact (v : ι→ℤ) (x : Linear ι) (k : ℕ) (o : Option ℕ) :
    AndGuards v (minSet x k o) ↔
      match o with | none => (k:ℤ)≤x.eval v | some n => x.eval v=(n:ℤ) := by
  cases o with
  | none => simp [minSet,AndGuards,Guard.holds,Linear.eval]
  | some n => exact eqLit_exact x n v

def pinRows (fs : Fin n→Linear ι) (cap : ℕ) (sig : Fin n→Option ℕ) :
    List (Guard ι) := (List.finRange n).flatMap fun i => minSet (fs i) cap (sig i)

def Pinned (cap : ℕ) (sig : Fin n→Option ℕ) (f : Fin n→ℕ) : Prop :=
  ∀ i, match sig i with | none => cap≤f i | some k => f i=k

theorem pinRows_exact (v : ι→ℤ) (fs : Fin n→Linear ι) (f : Fin n→ℕ)
    (E : ∀ i,(fs i).eval v=(f i:ℤ)) (cap : ℕ) (sig : Fin n→Option ℕ) :
    AndGuards v (pinRows fs cap sig) ↔ Pinned cap sig f := by
  simp only [pinRows,andFlat,List.mem_finRange,true_implies,minSet_exact,E,Pinned]
  apply forall_congr'
  intro i
  cases sig i <;> simp

theorem radiusPinned (n : ℕ) (sig : Fin q→Option ℕ) (r : Fin q→ℕ)
    (S : sig∈enumerate (options true n) q) :
    Pinned n sig r ↔ RadiusProfileOK n sig r := by
  have C i := (options_exact true n (sig i)).mp ((enumerate_exact _ _).mp S i)
  apply forall_congr'
  intro i
  specialize C i
  cases E : sig i <;> simp_all

def fixed (sig : Fin p→Option ℕ) : List ℕ :=
  (List.finRange p).filterMap sig

def opened (sig : Fin p→Option ℕ) : List (Fin p) :=
  (List.finRange p).filter fun i => (sig i).isNone

theorem packed_perm (sig : Fin p→Option ℕ) (d : Fin p→ℕ) {cap : ℕ}
    (V : Pinned cap sig d) : (fixed sig ++ (opened sig).map d).Perm (List.ofFn d) := by
  rw [List.ofFn_eq_map]
  unfold fixed opened
  generalize List.finRange p = is
  induction is with
  | nil => simp
  | cons i is ih =>
    have H := V i
    cases E : sig i with
    | none =>
      simp only [List.filterMap_cons_none,E,List.filter_cons,Option.isNone_none,if_true,List.map_cons]
      exact List.Perm.trans (List.perm_middle) (List.Perm.cons _ ih)
    | some k =>
      simp only [E] at H
      simpa [List.filterMap_cons,E,H] using List.Perm.cons k ih

theorem fixed_lt (sig : Fin p→Option ℕ) (cap : ℕ) (b : Bool)
    (S : sig∈enumerate (options b cap) p) : ∀ d∈fixed sig, d<cap := by
  intro d D
  obtain ⟨i,_,E⟩ := List.mem_filterMap.mp D
  have F := (enumerate_exact _ _).mp S i
  exact (options_exact b cap _).mp (E ▸ F)

theorem opened_nil (sig : Fin p→Option ℕ) (cap : ℕ)
    (S : sig∈enumerate (options false cap) p) : opened sig=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i I
  have E := (List.mem_filter.mp I).2
  have F := (options_exact false cap _).mp ((enumerate_exact _ _).mp S i)
  cases sig i <;> simp_all

theorem fixed_complete (d : Fin p→ℕ) (cap : ℕ) (A : ∀ i,d i<cap) :
    ∃ sig∈enumerate (options false cap) p, Pinned cap sig d := by
  refine ⟨some ∘ d,(enumerate_exact _ _).mpr (fun i =>
    (options_exact false cap _).mpr (A i)),fun i => rfl⟩

theorem open_complete (d : Fin p→ℕ) (cap : ℕ) :
    ∃ sig∈enumerate (options true cap) p, Pinned cap sig d := by
  let sig i := if d i<cap then some (d i) else none
  refine ⟨sig,(enumerate_exact _ _).mpr ?_,?_⟩
  · intro i
    apply (options_exact true cap _).mpr
    by_cases H : d i<cap <;> simp [sig,H]
  · intro i
    by_cases H : d i<cap <;> simp [sig,H,Nat.le_of_not_gt]

def packFlag (m p q : ℕ) : Bool :=
  if m<tinyLimit p q then false else decide (tailLimit p q≤m)

theorem packFlag_exact (m p q : ℕ) : packFlag m p q=decide (tailLimit p q≤m) := by
  unfold packFlag
  split
  · rename_i H
    have E : ¬tailLimit p q≤m :=
      Nat.not_le_of_lt (H.trans_le (le_max_left _ _))
    simp [E]
  · rfl
def packCap (m p q : ℕ) : ℕ := if packFlag m p q then tinyLimit p q else m^2+1
def packBound (m p q : ℕ) : ℕ := if packFlag m p q then tinyLimit p q else m^2

theorem fixed_fee_iff {r : Fin q→ℕ} (R : ∀ i,r i<m) (I : Function.Injective r)
    (d : Fin p→ℕ) (sig : Fin p→Option ℕ)
    (S : sig∈enumerate (options (packFlag m p q) (packCap m p q)) p)
    (V : Pinned (packCap m p q) sig d) :
    FeeCondition (m:=m) r (packBound m p q) (fixed sig) (((opened sig).map d).sum) ↔
      Fit (reserved R) (List.ofFn d) := by
  let a := fixed sig
  let u := (opened sig).map d
  have P : (a++u).Perm (List.ofFn d) := packed_perm sig d V
  have F : ∀ k∈a, k<packCap m p q := fixed_lt sig _ _ S
  change FeeCondition (m:=m) r (packBound m p q) a u.sum ↔ _
  have E : Fit (reserved R) (List.ofFn d) ↔ Fit (reserved R) (a++u) :=
    ⟨fun H => H.permute P.symm,fun H => H.permute P⟩
  rw [E]
  by_cases H : tailLimit p q≤m
  · have C : packCap m p q=tinyLimit p q := by simp [packCap,packFlag_exact,H]
    rw [C] at F V
    let b := u.filter fun x => decide (x<tailLimit p q)
    let t := u.filter fun x => !decide (x<tailLimit p q)
    have U : (b++t).Perm u := List.filter_append_perm _ _
    have B : ∀ x∈b, tinyLimit p q≤x ∧ x<tailLimit p q := by
      intro x X
      obtain ⟨M,L⟩ := List.mem_filter.mp X
      obtain ⟨i,J,rfl⟩ := List.mem_map.mp M
      have K : sig i=none := Option.isNone_iff_eq_none.mp (List.mem_filter.mp J).2
      exact ⟨by simpa [K] using V i,of_decide_eq_true L⟩
    have T : ∀ x∈t, tailLimit p q≤x := by
      intro x X
      simpa [Nat.not_lt] using (List.mem_filter.mp X).2
    have N := ((List.Perm.refl a).append U).trans P
    have count : a.length+b.length+t.length≤p := by
      simpa [List.length_append,Nat.add_assoc] using N.length_eq.le
    have M : u.sum=b.sum+t.sum := by simpa using U.sum_eq.symm
    have Y : Fit (reserved R) (a++u) ↔ Fit (reserved R) (a++b++t) := by
      rw [List.append_assoc]
      exact ⟨fun F => F.permute ((List.Perm.refl a).append U.symm),
        fun F => F.permute ((List.Perm.refl a).append U)⟩
    have W := fit_three_band (reserved R) (profileOf a) b t (card_reserved R I).le
      count H (fun i => F _ (List.getElem_mem i.isLt)) B T
    rw [of_profileOf] at W
    rw [Y,W,fee_condition_exact R I,M]
    simp [packBound,packFlag_exact,H,Nat.add_assoc]
  · have C : packCap m p q=m^2+1 := by simp [packCap,packFlag_exact,H]
    have O : opened sig=[] := opened_nil sig _ (by simpa [packFlag_exact,H] using S)
    have W : u=[] := by simp [u,O]
    rw [W,List.append_nil]
    have G := fit_with_dp (n:=0) (reserved R) (profileOf a) (fun i : Fin 0 => Fin.elim0 i)
      (card_reserved R I).le (D:=m^2) (fun i => by
        have Z := F _ (List.getElem_mem i.isLt)
        rw [C] at Z
        change a[i.val]≤m^2
        omega)
      (Q:=(reserved R).card+∑ i, (profileOf a i).sqrt) le_rfl (Or.inl (by omega))
    rw [of_profileOf,List.ofFn_zero,List.append_nil] at G
    rw [G]
    simp [packBound,packFlag_exact,H,fee_condition_exact R I]

end BurningVerified.Symbolic.FastMatrix
