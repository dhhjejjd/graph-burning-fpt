import ExactOddPartition
import ReserveExec
import RefillExec

namespace BurningPartition
open BurningOrdinary BurningReserve BurningRefill

def atGadget (gs : List Gadget) (i : ℕ) : Gadget :=
  gs[i]?.getD ⟨0,[]⟩

def nominal (p K : ℕ) (gs : List Gadget) : Fin (p+1) → ℕ :=
  let front : Fin p → ℕ := fun i => baseline (atGadget gs i).blocks.flatten + 5*K
  Fin.lastCases (mass odd (gs.flatMap items) - ∑ i, front i) front

def refillAt (p n K : ℕ) (out : List (List ℕ × ℕ)) (gs : List Gadget) (i : Fin p) :
    List ℕ × List ℕ :=
  let g := atGadget gs i
  let x := 5*K + carryAt out 0 (i.val+1) - carryAt out 0 i.val
  runGadget n g.single x g.blocks

def assemble (p : ℕ) (O : Fin (p+1) → List ℕ) (left right : Fin p → List ℕ) :
    Fin (p+1) → List ℕ :=
  let R : Fin (p+1) → List ℕ := Fin.lastCases (List.ofFn right).flatten left
  fun i => O i ++ R i

def exactRun (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ) :
    Option (Fin (p+1) → List ℕ) := do
  let gs ← buildGadgets H n K p
  let rs := gs.flatMap items
  let R := rs.toFinset
  let bs := List.ofFn (fun i => D i - nominal p K gs i)
  let (placed,ds) ← largeGroups odd (stream H R K (m-K)) bs
  let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
  let O : Fin (p+1) → List ℕ := fun i => charged placed i ++ selectedAt out i
  pure (assemble p O (fun i => (refillAt p n K out gs i).1) (fun i => (refillAt p n K out gs i).2))

theorem assemble_perm (p : ℕ) (O : Fin (p+1) → List ℕ)
    (G : Fin p → Gadget) (left right : Fin p → List ℕ)
    (P : ∀ i, (left i ++ right i).Perm (items (G i))) :
    (List.ofFn (assemble p O left right)).flatten.Perm
      ((List.ofFn O).flatten ++ (List.ofFn (fun i => items (G i))).flatten) := by
  let pool := (List.ofFn right).flatten
  let R : Fin (p+1) → List ℕ := Fin.lastCases pool left
  change (List.ofFn (fun i => O i ++ R i)).flatten.Perm _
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
theorem exactRun_ok
    (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ)
    (power : K = 2*2^n) (large : 16 ≤ K)
    (cutoff : 8*((p+1)+H.card+1) ≤ K)
    (room : 2*(H.card+p*(24*n+1)) < K/4)
    (enoughIndices : K/2 ≤ m)
    (demand : ∀ i, (K/2)^2 ≤ D i)
    (total : ∑ i, D i = mass odd (stream H ∅ 0 m)) :
    ∃ B : Fin (p+1) → List ℕ,
      exactRun H p n K m D=some B ∧
      (List.ofFn B).flatten.Perm (stream H ∅ 0 m) ∧
      ∀ i, mass odd (B i) = D i := by
  classical
  obtain ⟨gs,GS,GL,WF,nd,loc⟩ := buildGadgets_ok H n K p power room
  let G : Fin p → Gadget := fun i => atGadget gs i.val
  have Gv (i : Fin p) : G i = gs[i.val]'(by rw [GL]; exact i.isLt) := by
    have P : i.val<gs.length := by rw [GL]; exact i.isLt
    simp [G, atGadget, getElem?_pos gs i.val P]
  have fo : List.ofFn G = gs := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < p
    · rw [List.getElem?_ofFn,dif_pos h,Gv,getElem?_pos gs i (by omega : i < gs.length)]
    · rw [List.getElem?_ofFn,dif_neg h,List.getElem?_eq_none (by omega)]
  have gm : ∀ i, G i ∈ gs := fun i => by rw [Gv]; exact List.getElem_mem _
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
  let beta : Fin (p+1) → ℕ := nominal p K gs
  have betaSum : ∑ i, beta i = mass odd rs := by
    rw [Fin.sum_univ_castSucc]
    simp only [beta,nominal,Fin.lastCases_castSucc,Fin.lastCases_last]
    change (∑ i : Fin p, front i) + (mass odd rs-(∑ i : Fin p, front i)) = mass odd rs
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
  obtain ⟨placed,ds,Exec,L,covered,S⟩ := ordinary_stages_general H R (K/2) K m bs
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
  let Lr : Fin p → List ℕ × List ℕ := fun i => refillAt p n K out gs i
  have fits : ∀ i : Fin p,
      ((Lr i).1++(Lr i).2).Perm (items (G i)) ∧
      mass odd (O i.castSucc ++ (Lr i).1) = D i.castSucc := by
    intro i
    let cl := carryAt out 0 i.val
    let cr := carryAt out 0 (i.val+1)
    let x := 5*K + cr - cl
    have Hcl : cl < 2*K := cBounds i.val
    have Hcr : cr < 2*K := cBounds (i.val+1)
    obtain ⟨P,B⟩ := runGadget_ok n K (G i).single x (G i).blocks
      (well i).2 (well i).1 power large (gl i) (by dsimp [x]; omega) (by dsimp [x]; omega)
    refine ⟨P,?_⟩
    have b := netBalance i.castSucc
    have E : beta i.castSucc = front i := by simp [beta,nominal,front,G]
    have nom : budgetAt bs i + front i = D i.castSucc := by
      change budgetAt bs i.castSucc + front i = D i.castSucc
      rw [← E, Ba i.castSucc]
      exact b
    change mass odd ((charged placed i.val ++ selectedAt out i.val) ++ (Lr i).1) = _
    apply with_reserve_at odd L S i.val (front i) (D i.castSucc) (Lr i).1 nom
    change mass odd (Lr i).1 + cl = front i + cr
    have B' : mass odd (Lr i).1 = baseline (G i).blocks.flatten + x := B
    rw [B']
    dsimp [front,x]
    omega
  let B := assemble p O (fun i => (Lr i).1) (fun i => (Lr i).2)
  have early (i : Fin p) : B i.castSucc = O i.castSucc ++ (Lr i).1 := by
    simp [B,assemble]
  have P := assemble_perm p O G (fun i => (Lr i).1) (fun i => (Lr i).2) (fun i => (fits i).1)
  have APP := Operm.append_right rs
  have RS : rs = (List.ofFn (fun i => items (G i))).flatten := by
    unfold rs
    rw [← fo, gadget_flatten]
  rw [← RS] at P
  have finalP := P.trans (APP.trans available)
  refine ⟨B,?_,finalP,?_⟩
  · simp only [exactRun,GS]
    change (do
      let q ← largeGroups odd (stream H R K (m-K)) bs
      pure (assemble p (fun i => charged q.1 i ++ selectedAt
        (smallGroups odd q.2 0 (stream H R 0 (min m K)).reverse) i)
        (fun i => (refillAt p n K (smallGroups odd q.2 0 (stream H R 0 (min m K)).reverse) gs i).1)
        (fun i => (refillAt p n K (smallGroups odd q.2 0 (stream H R 0 (min m K)).reverse) gs i).2))) = some B
    rw [Exec]
    rfl
  have allMass := mass_perm odd finalP
  rw [flatMass,← total,Fin.sum_univ_castSucc, Fin.sum_univ_castSucc D] at allMass
  have earlyWeight : ∀ i : Fin p, mass odd (B i.castSucc) = D i.castSucc := by
    intro i
    rw [early]
    exact (fits i).2
  have ff : (∑ i : Fin p, mass odd (B i.castSucc)) = ∑ i : Fin p, D i.castSucc :=
    Finset.sum_congr rfl (fun i _ => earlyWeight i)
  have lastWeight : mass odd (B (Fin.last p)) = D (Fin.last p) := by
    rw [ff] at allMass
    exact Nat.add_left_cancel allMass
  exact Fin.lastCases lastWeight earlyWeight

#print axioms exactRun_ok
end BurningPartition
