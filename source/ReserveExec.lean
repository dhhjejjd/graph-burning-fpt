import ReserveLayout
import Mathlib.Data.List.Basic

namespace BurningReserve

def chooseAnchor (N d : ℕ) (U : Finset ℕ) : Option ℕ :=
  (List.range (N-d)).find? fun a => decide (a∉U ∧ a+d∉U)

theorem chooseAnchor_ok (N d : ℕ) (U : Finset ℕ) (room : 2*U.card<N-d) :
    ∃ a, chooseAnchor N d U=some a ∧ a<N-d ∧ a∉U ∧ a+d∉U := by
  unfold chooseAnchor
  cases E : (List.range (N-d)).find? (fun a => decide (a∉U ∧ a+d∉U)) with
  | none =>
    obtain ⟨a,A,B,C⟩ := BurningMirror.pairAvailable N d U room
    have H := List.find?_eq_none.mp E a (List.mem_range.mpr A)
    simp [B,C] at H
  | some a =>
    have F : decide (a∉U ∧ a+d∉U)=true := List.find?_some (p:=fun x : ℕ => decide (x∉U ∧ x+d∉U)) E
    exact ⟨a,rfl,List.mem_range.mp (List.mem_of_find?_eq_some E),of_decide_eq_true F⟩

def reserveRun (N : ℕ) (used : Finset ℕ) : List ℕ → Option (List ℕ)
  | [] => some []
  | d::ds => do
    let a ← chooseAnchor N d used
    let more := used ∪ (block a d).toFinset
    let tail ← reserveRun N more ds
    pure (a::tail)

theorem reserveRun_ok (N D : ℕ) (used : Finset ℕ) (ds : List ℕ)
    (bounded : ∀ d∈ds, d≤D) (room : 2*(used.card+cost ds)<N-D) :
    ∃ as, reserveRun N used ds=some as ∧ as.length=ds.length ∧
      (labels as ds).Nodup ∧ (∀ a∈labels as ds,a<N ∧ a∉used) := by
  induction ds generalizing used with
  | nil => exact ⟨[],rfl,rfl,by simp [labels],by simp [labels]⟩
  | cons d ds ih =>
    have bd := bounded d (by simp)
    obtain ⟨a,find,ha,af,af'⟩ := chooseAnchor_ok N d used (by omega)
    let more := used ∪ (block a d).toFinset
    have count : more.card ≤ used.card + slots d := by
      have H := Finset.card_union_le used (block a d).toFinset
      have J := List.toFinset_card_le (block a d)
      rw [length_block] at J
      exact H.trans (Nat.add_le_add_left J _)
    have step : 2*(more.card + cost ds) < N-D := by
      change 2*(used.card+(slots d+cost ds))<N-D at room
      omega
    obtain ⟨later,P,len,nd,valid⟩ := ih more (fun x hx => bounded x (by simp [hx])) step
    refine ⟨a::later,?_,by simp [len],?_,?_⟩
    · simp only [reserveRun,find]
      change (do let s ← reserveRun N more ds; pure (a::s))=some (a::later)
      rw [P]; rfl
    · rw [show labels (a::later) (d::ds) = block a d ++ labels later ds from rfl,List.nodup_append]
      refine ⟨block_nodup a d,nd,?_⟩
      intro x X y Y E
      subst y
      exact (valid x Y).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr X))
    · intro x hx
      change x∈block a d ++ labels later ds at hx
      rcases List.mem_append.mp hx with hx|hx
      · rcases block_cases hx with rfl|rfl
        · exact ⟨by omega,af⟩
        · exact ⟨by omega,af'⟩
      · exact ⟨(valid x hx).1,fun M => (valid x hx).2 (Finset.mem_union_left _ M)⟩

def readBlocks (n : ℕ) : ℕ → List ℕ → List (List (ℕ×ℕ))
  | 0,_ => []
  | b+1,as =>
    let ds := BurningRefill.binarySteps n
    makePairs (as.take ds.length) ds :: readBlocks n b (as.drop ds.length)

theorem readBlocks_ok (n b : ℕ) (as : List ℕ)
    (len : as.length=(repeatSteps (BurningRefill.binarySteps n) b).length) :
    (readBlocks n b as).length=b ∧
    (∀ ps∈readBlocks n b as, BurningRefill.differences ps=BurningRefill.binarySteps n ∧
      ∀ z∈ps,z.1≤z.2) ∧
    BurningRefill.endpoints (readBlocks n b as).flatten =
      labels as (repeatSteps (BurningRefill.binarySteps n) b) := by
  induction b generalizing as with
  | zero => simp [readBlocks,repeatSteps,BurningRefill.endpoints,labels]
  | succ b ih =>
    let ds := BurningRefill.binarySteps n
    let x := as.take ds.length
    let y := as.drop ds.length
    have X : x.length=ds.length := by simp [x,ds,len,repeatSteps]
    have Y : y.length=(repeatSteps ds b).length := by simp [y,ds,len,repeatSteps]
    have P := makePairs_spec x ds X (fun d D => ((binarySteps_properties n).2 d D).1)
    obtain ⟨L,W,E⟩ := ih y Y
    change (makePairs x ds :: readBlocks n b y).length=b+1 ∧ _ ∧ _
    refine ⟨by simp [L],?_,?_⟩
    · change ∀ ps∈makePairs x ds :: readBlocks n b y, _
      intro s S
      rcases List.mem_cons.mp S with rfl|S
      · exact ⟨P.1,P.2.1⟩
      · exact W s S
    · change BurningRefill.endpoints (makePairs x ds ++ (readBlocks n b y).flatten) =
        labels as (ds ++ repeatSteps ds b)
      simp only [BurningRefill.endpoints,List.flatMap_append]
      change BurningRefill.endpoints (makePairs x ds) ++
        BurningRefill.endpoints (readBlocks n b y).flatten = _
      rw [P.2.2,E,← labels_append X,List.take_append_drop]

def readGadgets (n : ℕ) : ℕ → List ℕ → List Gadget
  | 0,_ => []
  | _+1,[] => []
  | k+1,a::as =>
    let width := (repeatSteps (BurningRefill.binarySteps n) 12).length
    ⟨a,readBlocks n 12 (as.take width)⟩ :: readGadgets n k (as.drop width)

theorem readGadgets_ok (n k : ℕ) (as : List ℕ)
    (len : as.length=(repeatSteps (gadgetSteps n) k).length) :
    (readGadgets n k as).length=k ∧
    (∀ g∈readGadgets n k as,WellFormed n g) ∧
    (readGadgets n k as).flatMap items = labels as (repeatSteps (gadgetSteps n) k) := by
  induction k generalizing as with
  | zero => simp [readGadgets,repeatSteps,labels]
  | succ k ih =>
    cases as with
    | nil => simp [repeatSteps,gadgetSteps] at len
    | cons a as =>
      let ds := repeatSteps (BurningRefill.binarySteps n) 12
      let x := as.take ds.length
      let y := as.drop ds.length
      have F : as.length=ds.length+(repeatSteps (gadgetSteps n) k).length := by
        simp [repeatSteps,gadgetSteps,ds] at len ⊢
        omega
      have X : x.length=ds.length := by simp [x,F]
      have Y : y.length=(repeatSteps (gadgetSteps n) k).length := by simp [y,F]
      obtain ⟨L,W,E⟩ := ih y Y
      obtain ⟨L',W',E'⟩ := readBlocks_ok n 12 x X
      let g : Gadget := ⟨a,readBlocks n 12 x⟩
      change (g :: readGadgets n k y).length=k+1 ∧ _ ∧ _
      refine ⟨by simp [L],?_,?_⟩
      · change ∀ gg∈g :: readGadgets n k y,WellFormed n gg
        intro gg GG
        rcases List.mem_cons.mp GG with rfl|GG
        · exact ⟨L',W'⟩
        · exact W gg GG
      · change (a::BurningRefill.endpoints (readBlocks n 12 x).flatten) ++
          (readGadgets n k y).flatMap items = a::labels as (ds ++ repeatSteps (gadgetSteps n) k)
        rw [E',E]
        simp only [List.cons_append,List.cons.injEq,true_and]
        rw [← labels_append X,List.take_append_drop]

def buildGadgets (H : Finset ℕ) (n K k : ℕ) : Option (List Gadget) :=
  (reserveRun (K/2) H (repeatSteps (gadgetSteps n) k)).map (readGadgets n k)

theorem buildGadgets_ok (H : Finset ℕ) (n K k : ℕ) (power : K=2*2^n)
    (room : 2*(H.card+k*(24*n+1))<K/4) :
    ∃ gs, buildGadgets H n K k=some gs ∧ gs.length=k ∧
      (∀ g∈gs,WellFormed n g) ∧ (gs.flatMap items).Nodup ∧
      (∀ a∈gs.flatMap items,a<K/2 ∧ a∉H) := by
  let ds := repeatSteps (gadgetSteps n) k
  have b : ∀ x∈ds,x≤K/4 := by
    intro x hx
    have P := repeatSteps_mem (gadgetSteps n) k x hx
    change x ∈ 0::repeatSteps (BurningRefill.binarySteps n) 12 at P
    rcases List.mem_cons.mp P with rfl|P
    · omega
    · have J := (binarySteps_properties n).2 x (repeatSteps_mem _ _ _ P)
      omega
  have C : cost ds = k*(24*n+1) := by
    dsimp [ds]
    rw [cost_repeat]
    change k*(slots 0+cost (repeatSteps (BurningRefill.binarySteps n) 12)) = _
    rw [cost_repeat,(binarySteps_properties n).1]
    simp only [slots,if_true]
    ring
  obtain ⟨as,Z,L,N,U⟩ := reserveRun_ok (K/2) (K/4) H ds b (by rw [C]; omega)
  obtain ⟨B,W,E⟩ := readGadgets_ok n k as L
  refine ⟨readGadgets n k as,?_,B,W, E.symm ▸ N, E.symm ▸ U⟩
  change (reserveRun (K/2) H ds).map (readGadgets n k)=_
  rw [Z]
  rfl

#print axioms buildGadgets_ok
end BurningReserve
