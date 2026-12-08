import CompactCutoff
import BatchCount

namespace BurningPartition.CompactSize
open BurningOrdinary BurningOrdinary.Batch BurningReserve BurningRefill
open BurningVerified.CapacityList

theorem pick_subset {α : Type*} (w : α → ℕ) (bs : List ℕ) (c : ℕ) (xs : List α)
    (row : List α × ℕ) (R : row∈smallGroups w bs c xs) :
    ∀ x∈row.1, x∈xs := by
  induction bs generalizing c xs with
  | nil => simp [smallGroups] at R
  | cons b bs ih =>
    cases E : cut w (b+c) xs with
    | mk pre post =>
      have J := cut_spec w xs (b+c)
      rw [E] at J
      have A : pre++post=xs := J.1
      simp only [smallGroups,E,List.mem_cons] at R
      rcases R with rfl|R
      · intro x X
        rw [← A]
        exact List.mem_append_left _ X
      · intro x X
        rw [← A]
        exact List.mem_append_right _ (ih _ _ R x X)

theorem selected_subset {α : Type*} (w : α → ℕ) (bs : List ℕ) (c : ℕ) (xs : List α)
    (i : ℕ) {x : α} (X : x∈selectedAt (smallGroups w bs c xs) i) :
    x∈xs := by
  unfold selectedAt at X
  cases E : (smallGroups w bs c xs)[i]? with
  | none => simp [E] at X
  | some row =>
    exact pick_subset w bs c xs row (List.mem_of_getElem? E) x (by simpa [E] using X)

theorem binary_items (n : ℕ) (ps : List (ℕ×ℕ)) (t x : ℕ)
    (X : x∈(runBinary n ps t).1++(runBinary n ps t).2) : x∈endpoints ps := by
  induction n generalizing ps t with
  | zero => simp [runBinary] at X
  | succ n ih =>
    cases ps with
    | nil => simp [runBinary] at X
    | cons z ps =>
      obtain ⟨a,b⟩ := z
      by_cases L : t≤2^n-1
      · simp only [runBinary,if_pos L,put,List.mem_append,List.mem_cons] at X
        rcases X with ((rfl|A)|(rfl|B))
        · simp [endpoints]
        · exact List.mem_append_right _ (ih ps t (List.mem_append_left _ A))
        · simp [endpoints]
        · exact List.mem_append_right _ (ih ps t (List.mem_append_right _ B))
      · simp only [runBinary,if_neg L,put,List.mem_append,List.mem_cons] at X
        rcases X with ((rfl|A)|(rfl|B))
        · simp [endpoints]
        · exact List.mem_append_right _ (ih ps _ (List.mem_append_left _ A))
        · simp [endpoints]
        · exact List.mem_append_right _ (ih ps _ (List.mem_append_right _ B))

theorem block_items (n : ℕ) (ps : List (List (ℕ×ℕ))) (t x : ℕ)
    (X : x∈(runBlocks n ps t).1++(runBlocks n ps t).2) :
    x∈endpoints ps.flatten := by
  induction ps generalizing t with
  | nil => simp [runBlocks] at X
  | cons p ps ih =>
    simp only [runBlocks,joinOut,List.mem_append] at X
    simp only [List.flatten_cons,endpoints,List.flatMap_append]
    rcases X with ((A|A)|(A|A))
    · exact List.mem_append_left _ (binary_items n p _ x (List.mem_append_left _ A))
    · exact List.mem_append_right _ (ih _ (List.mem_append_left _ A))
    · exact List.mem_append_left _ (binary_items n p _ x (List.mem_append_right _ A))
    · exact List.mem_append_right _ (ih _ (List.mem_append_right _ A))

theorem gadget_items (n s t x : ℕ) (ps : List (List (ℕ×ℕ)))
    (X : x∈(runGadget n s t ps).1++(runGadget n s t ps).2) :
    x∈s::endpoints ps.flatten := by
  by_cases L : t%2=0
  · simp only [runGadget,if_pos L,List.mem_append,List.mem_cons] at X ⊢
    rcases X with A|(rfl|A)
    · exact Or.inr (block_items n ps _ x (List.mem_append_left _ A))
    · exact Or.inl rfl
    · exact Or.inr (block_items n ps _ x (List.mem_append_right _ A))
  · simp only [runGadget,if_neg L,List.mem_append,List.mem_cons] at X ⊢
    rcases X with (rfl|A)|A
    · exact Or.inl rfl
    · exact Or.inr (block_items n ps _ x (List.mem_append_left _ A))
    · exact Or.inr (block_items n ps _ x (List.mem_append_right _ A))

theorem owned_count (g : ℕ) (lots : List Lot) :
    ∑ i : Fin g,(owned lots i).length ≤ lots.length := by
  classical
  induction lots with
  | nil => simp [owned]
  | cons x xs ih =>
    have Q (i : Fin g) : (owned (x::xs) i).length =
      (if x.owner=i.val then 1 else 0)+(owned xs i).length := by
      by_cases J : x.owner=i.val <;> simp [owned,J,Nat.add_comm]
    simp_rw [Q,Finset.sum_add_distrib,List.length_cons]
    have L : (∑ i : Fin g, if x.owner=i.val then (1:ℕ) else 0)≤1 := by
      by_cases G : x.owner<g
      · let j : Fin g := ⟨x.owner,G⟩
        have J (i : Fin g) : x.owner=i.val ↔ j=i :=
          ⟨fun H => Fin.ext (show j.val=i.val from H),fun H => congrArg Fin.val H⟩
        simp_rw [J]
        simp
      · have J (i : Fin g) : x.owner≠i.val := by have := i.isLt; omega
        simp [J]
    omega


theorem refill_low (H : Finset ℕ) (p n K : ℕ) (gs : List Gadget)
    (out : List (List ℕ×ℕ)) (GL : gs.length=p)
    (Low : ∀ x∈gs.flatMap items,x<K/2 ∧ x∉H) :
    ∀ i : Fin p, ∀ x∈(refillAt p n K out gs i).1++(refillAt p n K out gs i).2,x<K := by
  intro i x X
  have G : (atGadget gs i)∈gs := by
    have I : i.val<gs.length := by rw [GL]; exact i.isLt
    simp only [atGadget,getElem?_pos gs i.val I,Option.getD_some]
    exact List.getElem_mem I
  have A : x∈items (atGadget gs i) := gadget_items _ _ _ x _ X
  have L := (Low x (List.mem_flatMap.mpr ⟨_,G,A⟩)).1
  omega

theorem exactCompact_count (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : exactCompact H p n K m D=some B)
    (Good : admissible p H.card n) (Power : K=2*2^n)
    (DC : ∀ i,D i≤m^2)
    (Valid : (List.ofFn (expandGroups B)).flatten.Perm (stream H ∅ 0 m)) :
    (∑ i,(B i).length) ≤ K+(p+1)*(H.card+K/2+1+(p+1)*logCredit (m^2)) := by
  obtain ⟨_,_,W⟩ := Good
  have M : p*(24*n+1)≤p*(24*(n+1)+1) := Nat.mul_le_mul_left p (by omega)
  have Room : 2*(H.card+p*(24*n+1))<K/4 := by rw [Power]; omega
  obtain ⟨gs,GS,GL,_,_,Low⟩ := buildGadgets_ok H n K p Power Room
  unfold exactCompact at E
  simp only [GS,Bind.bind,Option.bind] at E
  let R := (gs.flatMap items).toFinset
  let bs := List.ofFn fun i => D i - nominal p K gs i
  change (fitRuns (eligibleRuns H R K (m-K)) bs).bind _ = some B at E
  cases F : fitRuns (eligibleRuns H R K (m-K)) bs with
  | none => rw [F] at E; contradiction
  | some v =>
    obtain ⟨lots,ds⟩ := v
    rw [F] at E
    let out := smallGroups odd ds 0 (stream H R 0 (min m K)).reverse
    let extra : Fin (p+1) → List ℕ :=
      Fin.lastCases (List.ofFn fun i : Fin p => (refillAt p n K out gs i).2).flatten
        (fun i => (refillAt p n K out gs i).1)
    let lo : Fin (p+1) → List ℕ := fun i => selectedAt out i ++ extra i
    have BE : B=(fun i : Fin (p+1) => owned lots i ++ singletons (lo i)) := (Option.some.inj E).symm
    have V1 : ∀ x∈bs, x≤m^2 := by
      intro x X
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp X
      exact (Nat.sub_le ..).trans (DC i)
    have V2 : R.card≤K/2 := by
      rw [← Finset.card_range (K/2)]
      exact Finset.card_le_card (fun x X => Finset.mem_range.mpr (Low x (List.mem_toFinset.mp X)).1)
    have HL := eligibleRecords_bound H R K m bs ds lots F V1
    have len : bs.length=p+1 := List.length_ofFn
    rw [len] at HL
    have Q : H.card+R.card+1+(p+1)*logCredit (m^2) ≤ H.card+K/2+1+(p+1)*logCredit (m^2) := by omega
    have High := (owned_count (p+1) lots).trans (HL.trans (Nat.mul_le_mul_left _ Q))
    have Extra (i : Fin (p+1)) (x : ℕ) (X : x∈extra i) : x<K := by
      revert X
      refine Fin.lastCases ?_ (fun t => ?_) i
      · intro X
        simp only [extra,Fin.lastCases_last] at X
        obtain ⟨row,J,T⟩ := List.mem_flatten.mp X
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp J
        exact refill_low H p n K gs out GL Low j x (List.mem_append_right _ T)
      · intro X
        have Y : x∈(refillAt p n K out gs t).1 := by simpa [extra] using X
        exact refill_low H p n K gs out GL Low t x (List.mem_append_left _ Y)
    have Bound (i : Fin (p+1)) (x : ℕ) (X : x∈lo i) : x<K := by
      rcases List.mem_append.mp X with J|J
      · have P := selected_subset odd ds 0 (stream H R 0 (min m K)).reverse i.val J
        have L : x<min m K := by simpa using ((mem_stream ..).mp (List.mem_reverse.mp P)).2.1
        exact L.trans_le (Nat.min_le_right _ _)
      · exact Extra i x J
    have P := flatten_pair (fun i : Fin (p+1) => expandRuns (owned lots i)) lo
    have BB : expandGroups B=fun i : Fin (p+1) => expandRuns (owned lots i)++lo i := by
      rw [BE]
      funext i
      simp [expandGroups,expandRuns_append,expand_singletons]
    rw [BB] at Valid
    have NN := (P.symm.trans Valid).nodup_iff.mpr (stream_nodup ..)
    have LD := (List.nodup_append.mp NN).2.1
    have LS : ((List.ofFn lo).flatten).toFinset ⊆ Finset.range K := by
      intro x X
      obtain ⟨row,A,T⟩ := List.mem_flatten.mp (List.mem_toFinset.mp X)
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp A
      exact Finset.mem_range.mpr (Bound i x T)
    have Lsize := Finset.card_le_card LS
    rw [List.toFinset_card_of_nodup LD,Finset.card_range,List.length_flatten,List.map_ofFn,List.sum_ofFn] at Lsize
    rw [BE]
    simp only [List.length_append,singletons,List.length_map,Finset.sum_add_distrib]
    rw [Nat.add_comm K]
    exact Nat.add_le_add High Lsize

theorem generated_count (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : checkedCompact H m p D=some B) :
    let K := 2*2^(findExponent p H.card)
    (∑ i,(B i).length) ≤ K+(p+1)*(H.card+K/2+1+(p+1)*logCredit (m^2)) := by
  let n := findExponent p H.card
  let K := 2*2^n
  obtain ⟨_,Good,_,W⟩ := (checkedCompact_iff H m p D).mp ⟨B,E⟩
  have C := (checkedCompact_iff H m p D).mp ⟨B,E⟩
  have X := (checkedCompact_valid H m p D B E).1
  let V := m^2-∑ x∈H,odd x
  let N : Fin (p+1) → ℕ := Fin.lastCases
    (D (Fin.last p) + (V-∑ i,D i)) (fun i => D i.castSucc)
  have NX : ∑ i,N i=V := by
    rw [Fin.sum_univ_castSucc]
    simp only [N,Fin.lastCases_castSucc,Fin.lastCases_last]
    have Dsum := Fin.sum_univ_castSucc D
    change ∑ i,D i≤V at W
    omega
  have Cap (i : Fin (p+1)) : N i≤m^2 := by
    have J : N i≤∑ j,N j := Finset.single_le_sum (f:=N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [NX] at J
    exact J.trans (Nat.sub_le ..)
  simp only [checkedCompact,compactScope_iff,if_pos C,oddCompact] at E
  exact exactCompact_count H p n K m N B E Good rfl Cap X

#print axioms generated_count

theorem generated_count_polynomial (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : checkedCompact H m p D=some B) :
    let U := 8192*(p+H.card+2)^2
    (∑ i,(B i).length) ≤ U+(p+1)*(H.card+U/2+1+(p+1)*logCredit (m^2)) := by
  dsimp only
  let K := 2*2^(findExponent p H.card)
  have A : K≤8192*(p+H.card+2)^2 := chosen_cutoff_quadratic p H.card
  apply (generated_count H m p D B E).trans
  exact Nat.add_le_add A (Nat.mul_le_mul_left _ (by omega))

#print axioms generated_count_polynomial
end BurningPartition.CompactSize
