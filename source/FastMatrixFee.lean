import FastMatrixPack
open scoped BigOperators
set_option maxHeartbeats 1500000
namespace BurningVerified.Symbolic.FastMatrix
open Corridors CapacityList BurningBand
variable {p q m : ℕ}

def exprSum {ι : Type*} : List (Linear ι) → Linear ι
  | [] => .lit 0
  | a::as => .add a (exprSum as)

theorem exprSum_exact {ι : Type*} (v : ι→ℤ) (l : List (Linear ι)) :
    (exprSum l).eval v=(l.map (Linear.eval v)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [exprSum,Linear.eval,ih]

def feeGuard (m fee : ℕ) (js : List (Fin p)) : Guard (BandVar q p) :=
  let rad := (List.finRange q).map fun i : Fin q => Linear.add (.add (gr i) (gr i)) (.lit 1)
  let rest := js.map fun j => ga j 2
  (.add (.add (.lit fee) (exprSum rad)) (exprSum rest), .lit ((m:ℤ)^2))

theorem feeGuard_exact (x r : Fin q→ℕ) (z : Fin p→Fin 3→ℕ) (m fee : ℕ)
    (js : List (Fin p)) :
    Guard.holds (bandVal x r z) (feeGuard (q:=q) m fee js) ↔
    (fee:ℤ)+(∑ i, (2*(r i:ℤ)+1))+(((js.map fun j => z j 2).sum:ℕ):ℤ)≤(m:ℤ)^2 := by
  have A : ((List.finRange q).map fun i => (2*(r i:ℤ)+1)).sum =
      ∑ i, (2*(r i:ℤ)+1) := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [feeGuard,Guard.holds,Linear.eval,exprSum_exact,List.map_map,
    Function.comp_def,gr,ga,bandVal,layoutVal,if_true,← two_mul,Nat.cast_list_sum,List.map_map]
  rw [A]

def demand (z : Fin p→Fin 3→ℕ) (j : Fin p) := z j 2

def bandCap (m : ℕ) (sig : Fin p→Option ℕ) (q : ℕ) : ℕ :=
  min m (packBound m p q/2+(fixed sig).length+q)

def feeRows (m : ℕ) (sig : Fin p→Option ℕ) (tau : Fin q→Option ℕ) (fee : ℕ) :
    List (Guard (BandVar q p)) :=
  pinRows (fun j => ga j 2) (packCap m p q) sig ++
    pinRows gr (bandCap m sig q) tau ++ [feeGuard m fee (opened sig)]

def feeChoices (m q p : ℕ) : List (List (Guard (BandVar q p))) :=
  (enumerate (options (packFlag m p q) (packCap m p q)) p).flatMap fun sig =>
    (enumerate (options true (bandCap m sig q)) q).filterMap fun tau =>
      (solve m q (packBound m p q) (lowBlocked tau) (profileOf (fixed sig))).map
        (feeRows m sig tau)

theorem feeRows_exact (x r : Fin q→ℕ) (z : Fin p→Fin 3→ℕ)
    (sig : Fin p→Option ℕ) (tau : Fin q→Option ℕ) (fee : ℕ) :
    AndGuards (bandVal x r z) (feeRows m sig tau fee) ↔
      Pinned (packCap m p q) sig (demand z) ∧
      Pinned (bandCap m sig q) tau r ∧
      (fee:ℤ)+(∑ i, (2*(r i:ℤ)+1))+((((opened sig).map (demand z)).sum:ℕ):ℤ)≤(m:ℤ)^2 := by
  rw [feeRows,andAppend,andAppend,
    pinRows_exact _ _ (demand z) (fun _ => rfl),pinRows_exact _ _ r (fun _ => rfl)]
  simp only [AndGuards,List.mem_singleton,forall_eq,feeGuard_exact,and_assoc]
  rfl

theorem feeChoices_exact (x r : Fin q→ℕ) (z : Fin p→Fin 3→ℕ)
    (R : ∀ i,r i<m) (I : Function.Injective r) :
    (∃ gs∈feeChoices m q p, AndGuards (bandVal x r z) gs) ↔
    Fit (reserved R) (List.ofFn (demand z)) := by
  simp only [feeChoices,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨sig,S,tau,T,fee,E,rfl⟩,H⟩
    obtain ⟨U,V,W⟩ := (feeRows_exact x r z sig tau fee).mp H
    exact (fixed_fee_iff R I (demand z) sig S U).mp
      ⟨tau,(radiusPinned _ _ _ T).mp V,fee,E,W⟩
  · intro H
    have K : ∃ sig∈enumerate (options (packFlag m p q) (packCap m p q)) p,
        Pinned (packCap m p q) sig (demand z) := by
      cases E : packFlag m p q with
      | false =>
        apply fixed_complete
        intro i
        have M := List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ :
          demand z i∈List.ofFn (demand z))
        have B := H.budget
        unfold freeMass at B
        simp [packCap,E]
        omega
      | true => exact open_complete _ _
    obtain ⟨sig,S,U⟩ := K
    obtain ⟨tau,V,fee,E,W⟩ := (fixed_fee_iff R I (demand z) sig S U).mpr H
    have T : tau∈enumerate (options true (bandCap m sig q)) q := by
      apply (enumerate_exact _ _).mpr
      intro i
      apply (options_exact _ _ _).mpr
      have P := V i
      cases F : tau i <;> simp_all [bandCap]
    exact ⟨_,⟨sig,S,tau,T,fee,E,rfl⟩,
      (feeRows_exact x r z sig tau fee).mpr ⟨U,(radiusPinned _ _ _ T).mpr V,W⟩⟩

end BurningVerified.Symbolic.FastMatrix
