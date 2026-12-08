import BinLedger
import ReserveLayout
import Round7Arithmetic
import Mathlib.Algebra.BigOperators.Fin

namespace BurningPartition
open BurningOrdinary BurningReserve BurningRefill

theorem mass_perm {α} (w : α → ℕ) {a b : List α} (h : a.Perm b) :
    mass w a = mass w b := (h.map w).sum_eq

theorem flatMass {α} (w : α → ℕ) {p : ℕ} (g : Fin p → List α) :
    mass w (List.ofFn g).flatten = ∑ i, mass w (g i) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ,List.flatten_cons,mass_append,ih,Fin.sum_univ_succ]

theorem flatMap_is_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem gadget_flatten {p : ℕ} (G : Fin p → Gadget) :
    (List.ofFn G).flatMap items = (List.ofFn (fun i => items (G i))).flatten := by
  simp [flatMap_is_flatten_map,List.map_ofFn, Function.comp_def]

theorem stream_reserve_perm (H : Finset ℕ) (m : ℕ)
    (rs : List ℕ) (nd : rs.Nodup) (low : ∀ r ∈ rs, r < m ∧ r ∉ H) :
    (stream H rs.toFinset 0 m ++ rs).Perm (stream H ∅ 0 m) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · rw [List.nodup_append]
    refine ⟨stream_nodup _ _ _ _,nd,?_⟩
    intro a ha b hb e
    subst b
    exact (mem_stream .. |>.mp ha).2.2.2 (List.mem_toFinset.mpr hb)
  · exact stream_nodup _ _ _ _
  · ext x
    simp only [List.mem_toFinset,List.mem_append,mem_stream, Nat.zero_le, Nat.zero_add,
      true_and,Finset.notMem_empty,not_false_eq_true,and_true]
    constructor
    · rintro (⟨hx,hH,_⟩ | hR)
      · exact ⟨hx,hH⟩
      · exact low x hR
    · intro ⟨hx,hH⟩
      by_cases hR : x ∈ rs
      · exact Or.inr hR
      · exact Or.inl ⟨hx,hH,hR⟩

theorem stream_odd_budget (H : Finset ℕ) (m : ℕ)
    (hH : H ⊆ Finset.range m) :
    mass odd (stream H ∅ 0 m) + ∑ x ∈ H, odd x = m^2 := by
  rw [mass_eq_toFinset _ (stream_nodup ..)]
  have E : (stream H ∅ 0 m).toFinset = Finset.range m \ H := by
    ext a
    simp [mem_stream]
  rw [E, Finset.sum_sdiff hH]
  exact BurningRound7.odd_sum m

theorem gadget_nominal_le (n K : ℕ) (g : Gadget) (wf : WellFormed n g)
    (power : K = 2*2^n) (large : 16 ≤ K) (small : odd g.single < K) :
    baseline g.blocks.flatten + 5*K ≤ mass odd (items g) := by
  obtain ⟨l,r,P,B⟩ := refill_round6 n K g.single (5*K) g.blocks wf.2 wf.1 power
    large small (by omega) (by omega)
  have E := mass_perm odd P
  rw [mass_append,B] at E
  exact E ▸ (Nat.le_add_right _ _)

theorem finish_grouped (p : ℕ) (O : Fin (p+1) → List ℕ)
    (G : Fin p → Gadget) (left right : Fin p → List ℕ)
    (P : ∀ i, (left i ++ right i).Perm (items (G i))) :
    ∃ B : Fin (p+1) → List ℕ,
      (∀ i : Fin p, B i.castSucc = O i.castSucc ++ left i) ∧
      (List.ofFn B).flatten.Perm ((List.ofFn O).flatten ++ (List.ofFn (fun i => items (G i))).flatten) := by
  let pool := (List.ofFn right).flatten
  let R : Fin (p+1) → List ℕ := Fin.lastCases pool left
  let B : Fin (p+1) → List ℕ := fun i => O i ++ R i
  refine ⟨B, by intro i; simp [B,R],?_⟩
  apply (flatten_pair O R).trans
  apply List.Perm.append_left
  rw [List.ofFn_succ_last (f:=R)]
  have Q : (fun i : Fin p => R i.castSucc) = left := by funext i; simp [R]
  rw [Q]
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,R,Fin.lastCases_last,pool]
  apply (flatten_pair left right).symm.trans
  have L : ∀ l : List (Fin p), (l.flatMap (fun i => left i ++ right i)).Perm
      (l.flatMap (fun i => items (G i))) := by
    intro l
    induction l with
    | nil => exact .nil
    | cons i l ih => exact (P i).append ih
  simpa only [flatMap_is_flatten_map,List.map_ofFn,Function.comp_def] using
    L (List.ofFn fun i : Fin p => i)

set_option maxHeartbeats 1500000 in
/-- Exact case of the original reserve/first-fit/prefix/refill proof.
    p counts non-adjustment bins. The input may end before the large-item scan. -/
theorem exact_partition_core
    (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ)
    (power : K = 2*2^n) (large : 16 ≤ K)
    (cutoff : 8*((p+1)+H.card+1) ≤ K)
    (room : 2*(H.card+p*(24*n+1)) < K/4)
    (enoughIndices : K/2 ≤ m)
    (demand : ∀ i, (K/2)^2 ≤ D i)
    (total : ∑ i, D i = mass odd (stream H ∅ 0 m)) :
    ∃ B : Fin (p+1) → List ℕ,
      (List.ofFn B).flatten.Perm (stream H ∅ 0 m) ∧
      ∀ i, mass odd (B i) = D i := by
  classical
  obtain ⟨gs,GL,WF,nd,loc⟩ := gadgets_exist H n K p power room
  let G : Fin p → Gadget := fun i => gs[i.val]'(by rw [GL]; exact i.isLt)
  have fo : List.ofFn G = gs := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < p
    · rw [List.getElem?_ofFn,dif_pos h,List.getElem?_eq_getElem (by omega : i < gs.length)]
    · rw [List.getElem?_ofFn,dif_neg h,List.getElem?_eq_none (by omega)]
  have gm : ∀ i, G i ∈ gs := fun i => List.getElem_mem (by rw [GL]; exact i.isLt)
  have well : ∀ i : Fin p, WellFormed n (G i) := fun i => WF _ (gm i)
  let rs := gs.flatMap items
  let R := rs.toFinset
  have low : ∀ r ∈ R, r < K/2 := fun r h => (loc r (List.mem_toFinset.mp h)).1
  have gl : ∀ i : Fin p, odd (G i).single < K := by
    intro i
    have S : (G i).single ∈ rs := List.mem_flatMap.mpr ⟨G i,gm i,by simp [items]⟩
    have h := (loc _ S).1
    unfold odd
    omega
  have available := stream_reserve_perm H m rs nd (fun a h =>
    ⟨by have E := (loc a h).1; omega,(loc a h).2⟩)
  have sameMass := mass_perm odd available
  rw [mass_append] at sameMass
  change mass odd (stream H R 0 m) + mass odd rs = _ at sameMass
  let front : Fin p → ℕ := fun i => baseline (G i).blocks.flatten + 5*K
  have frontLe : ∑ i, front i ≤ mass odd rs := by
    have U : ∑ i, front i ≤ ∑ i, mass odd (items (G i)) :=
      Finset.sum_le_sum (fun i _ => gadget_nominal_le n K (G i) (well i) power large (gl i))
    rw [← flatMass, ← gadget_flatten, fo] at U
    exact U
  let beta : Fin (p+1) → ℕ := Fin.lastCases (mass odd rs - ∑ i, front i) front
  have betaSum : ∑ i, beta i = mass odd rs := by
    rw [Fin.sum_univ_castSucc]
    simp only [beta,Fin.lastCases_castSucc,Fin.lastCases_last]
    omega
  have reserve_le : mass odd rs ≤ (K/2)^2 := by
    rw [mass_eq_toFinset rs nd,← BurningRound7.odd_sum (K/2)]
    have sub : R ⊆ Finset.range (K/2) := by
      intro x hx
      exact Finset.mem_range.mpr (low x hx)
    exact Finset.sum_le_sum_of_subset sub (f := odd)
  let net : Fin (p+1) → ℕ := fun i => D i - beta i
  have netBalance : ∀ i, net i + beta i = D i := by
    intro i
    have hb : beta i ≤ ∑ j, beta j := Finset.single_le_sum (f:=beta) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [betaSum] at hb
    have d := demand i
    dsimp [net]
    omega
  let bs := List.ofFn net
  have bslen : bs.length = p+1 := List.length_ofFn
  have bsSum : bs.sum = mass odd (stream H R 0 m) := by
    change (List.ofFn net).sum = _
    rw [List.sum_ofFn]
    have B := Finset.sum_congr (show (Finset.univ : Finset (Fin (p+1))) = Finset.univ from rfl)
      (fun i _ => netBalance i)
    rw [Finset.sum_add_distrib, betaSum] at B
    exact Nat.add_right_cancel (B.trans (total.trans sameMass.symm))
  obtain ⟨placed,ds,_,L,covered,S⟩ := ordinary_stages_general H R (K/2) K m bs
    low (by rwa [bslen]) (by rw [bslen]; omega) bsSum
  let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
  let O : Fin (p+1) → List ℕ := fun i => charged placed i ++ selectedAt out i
  have Operm : (List.ofFn O).flatten.Perm (stream H R 0 m) := by
    have J := flatten_ordinary odd L S covered
    have J' : (List.ofFn O).flatten.Perm
        (stream H R K (m-K) ++ (stream H R 0 (min m K)).reverse) := by
      have T : List.ofFn O =
          List.ofFn (fun i : Fin bs.length => charged placed i ++ selectedAt out i) := by
        apply List.ext_getElem?
        intro j
        simp [bslen,O]
      rw [T]
      exact J
    apply J'.trans
    rw [← stream_large_small H R K m]
    exact (List.reverse_perm _).append_left _
  have Ba : ∀ i : Fin (p+1), budgetAt bs i = net i := by
    intro i
    unfold budgetAt bs
    rw [List.getElem?_ofFn,dif_pos i.isLt]
    rfl
  have cBounds : ∀ i, carryAt out 0 i < 2*K :=
    carry_bound odd S (by omega)
  have fits : ∀ i : Fin p, ∃ l r,
      (l++r).Perm (items (G i)) ∧ mass odd (O i.castSucc ++ l) = D i.castSucc := by
    intro i
    let cl := carryAt out 0 i.val
    let cr := carryAt out 0 (i.val+1)
    let x := 5*K + cr - cl
    have Hcl : cl < 2*K := cBounds i.val
    have Hcr : cr < 2*K := cBounds (i.val+1)
    obtain ⟨l,r,P,B⟩ := refill_round6 n K (G i).single x (G i).blocks
      (well i).2 (well i).1 power large (gl i) (by dsimp [x]; omega) (by dsimp [x]; omega)
    refine ⟨l,r,P,?_⟩
    have b := netBalance i.castSucc
    have E : beta i.castSucc = front i := by simp [beta]
    have nom : budgetAt bs i + front i = D i.castSucc := by
      change budgetAt bs i.castSucc + front i = D i.castSucc
      rw [← E, Ba i.castSucc]
      exact b
    change mass odd ((charged placed i.val ++ selectedAt out i.val) ++ l) = _
    apply with_reserve_at odd L S i.val (front i) (D i.castSucc) l nom
    change mass odd l + cl = front i + cr
    rw [B]
    dsimp [front,x]
    omega
  choose l r Pr good using fits
  obtain ⟨B,early,P⟩ := finish_grouped p O G l r Pr
  have APP := Operm.append_right rs
  have RS : rs = (List.ofFn (fun i => items (G i))).flatten := by
    unfold rs
    rw [← fo, gadget_flatten]
  rw [← RS] at P
  have finalP := P.trans (APP.trans available)
  refine ⟨B,finalP,?_⟩
  have allMass := mass_perm odd finalP
  rw [flatMass,← total,Fin.sum_univ_castSucc, Fin.sum_univ_castSucc D] at allMass
  have earlyWeight : ∀ i : Fin p, mass odd (B i.castSucc) = D i.castSucc := by
    intro i
    rw [early]
    exact good i
  have ff : (∑ i : Fin p, mass odd (B i.castSucc)) = ∑ i : Fin p, D i.castSucc :=
    Finset.sum_congr rfl (fun i _ => earlyWeight i)
  have lastWeight : mass odd (B (Fin.last p)) = D (Fin.last p) := by omega
  exact Fin.lastCases lastWeight earlyWeight

#print axioms exact_partition_core
end BurningPartition
