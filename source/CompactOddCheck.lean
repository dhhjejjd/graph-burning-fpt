import CompactOdd

namespace BurningPartition.CompactCheck
open BurningOrdinary BurningOrdinary.Batch

/-- Endpoint-only scan; the final endpoint is tested even on an empty list. -/
def chain (m : ℕ) : ℕ → List Run → Bool
  | a,[] => decide (a=m)
  | a,r::rs => decide (a=r.lo ∧ r.lo<r.hi) && chain m r.hi rs

theorem chain_sound (m a : ℕ) (rs : List Run) (H : chain m a rs=true) :
    a≤m ∧ (expandRuns rs).Perm ((Run.mk a m).expand) := by
  induction rs generalizing a with
  | nil =>
    have E : a=m := by simpa [chain] using H
    subst a
    rw [expand_empty _ _ le_rfl]
    exact ⟨le_rfl,List.Perm.nil⟩
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨⟨E,L⟩,T⟩ := H
    obtain ⟨B,P⟩ := ih r.hi T
    have J : a≤r.hi := by omega
    refine ⟨J.trans B,?_⟩
    rw [expand_split a r.hi m J B]
    change (r.expand++expandRuns rs).Perm _
    have A : ({lo:=a,hi:=r.hi} : Run)=r := by cases r; simp_all
    rw [A]
    exact (P.append_left r.expand).trans List.perm_append_comm

def byLower (a b : Run) : Bool := decide (a.lo≤b.lo)
def sorted (rs : List Run) : List Run := rs.mergeSort byLower

theorem sorted_monotone (rs : List Run) :
    (sorted rs).Pairwise (fun r s => r.lo≤s.lo) := by
  unfold sorted
  simpa [byLower] using (List.pairwise_mergeSort (le := byLower)
    (fun a b c hab hbc => by simpa [byLower] using
      (show a.lo≤c.lo from (of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b => by simpa [byLower] using (le_total a.lo b.lo)) rs)

theorem chain_complete (m a : ℕ) (rs : List Run) (A : a≤m)
    (Mon : rs.Pairwise (fun r s => r.lo≤s.lo)) (Pos : ∀ r∈rs,r.lo<r.hi)
    (P : (expandRuns rs).Perm ((Run.mk a m).expand)) :
    chain m a rs=true := by
  induction rs generalizing a with
  | nil =>
    have E : a=m := by
      by_contra! U
      have X : a∈(Run.mk a m).expand := (expand_mem _ _).mpr ⟨le_rfl,by change a<m; omega⟩
      have Y := P.mem_iff.mpr X
      simp [expandRuns] at Y
    simp [chain,E]
  | cons r rs ih =>
    obtain ⟨M,S⟩ := List.pairwise_cons.mp Mon
    have L := Pos r (by simp)
    have start : r.lo∈expandRuns (r::rs) := List.mem_flatMap.mpr
      ⟨r,by simp,(expand_mem _ _).mpr ⟨le_rfl,L⟩⟩
    have last : r.hi-1∈expandRuns (r::rs) := List.mem_flatMap.mpr
      ⟨r,by simp,(expand_mem _ _).mpr ⟨by omega,by omega⟩⟩
    have X := (expand_mem _ _).mp (P.mem_iff.mp start)
    have Y := (expand_mem _ _).mp (P.mem_iff.mp last)
    have B : r.hi≤m := by change a≤r.hi-1 ∧ r.hi-1<m at Y; omega
    have E : a=r.lo := by
      by_contra! U
      have LT : a<r.lo := by change a≤r.lo ∧ r.lo<m at X; omega
      have IN : a∈(Run.mk a m).expand :=
        (expand_mem _ _).mpr ⟨le_rfl,by omega⟩
      obtain ⟨s,Z,K⟩ := List.mem_flatMap.mp (P.mem_iff.mpr IN)
      have LL := ((expand_mem _ _).mp K).1
      rcases List.mem_cons.mp Z with rfl|Z
      · omega
      · exact (not_le_of_gt LT) ((M s Z).trans LL)
    subst a
    rw [expand_split r.lo r.hi m L.le B] at P
    have PP : (r.expand++expandRuns rs).Perm ((Run.mk r.hi m).expand++r.expand) := by
      cases r
      exact P
    have T := (List.perm_append_left_iff r.expand).mp (PP.trans List.perm_append_comm)
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨True.intro,L⟩, ih _ B S (fun u U => Pos u (List.mem_cons_of_mem _ U)) T⟩

def cover (m : ℕ) (rs : List Run) : Bool := chain m 0 (sorted rs)

theorem cover_sound (m : ℕ) (rs : List Run) (C : cover m rs=true) :
    (expandRuns rs).Perm (descending 0 m) := by
  have P := (chain_sound m 0 _ C).2
  have E : (expandRuns (sorted rs)).Perm (expandRuns rs) :=
    (List.mergeSort_perm rs byLower).flatMap_right Run.expand
  have T := E.symm.trans P
  simpa [Run.expand] using T

theorem cover_complete (m : ℕ) (rs : List Run) (Pos : ∀ r∈rs,r.lo<r.hi)
    (P : (expandRuns rs).Perm (descending 0 m)) : cover m rs=true := by
  have PM := List.mergeSort_perm rs byLower
  apply chain_complete m 0 (sorted rs) (Nat.zero_le _) (sorted_monotone rs)
  · intro r R
    exact Pos r (PM.mem_iff.mp R)
  · have T := (PM.flatMap_right Run.expand).trans P
    simpa [Run.expand,sorted,expandRuns] using T

def ledger {p : ℕ} (H : Finset ℕ) (B : Fin (p+1) → List Run) : List Run :=
  singletons (holesList H) ++ (List.ofFn B).flatten

theorem expand_ledger {p : ℕ} (H : Finset ℕ) (B : Fin (p+1) → List Run) :
    expandRuns (ledger H B)=holesList H++(List.ofFn (expandGroups B)).flatten := by
  rw [ledger,expandRuns_append,expand_singletons]
  have L (bs : List (List Run)) : expandRuns bs.flatten=(bs.map expandRuns).flatten := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.flatten_cons,expandRuns_append,ih,List.map_cons]
  rw [L,List.map_ofFn]
  rfl

theorem holes_nodup (H : Finset ℕ) : (holesList H).Nodup := by
  change Multiset.Nodup (↑(holesList H) : Multiset ℕ)
  rw [holesList,sortedHoles_val]
  exact H.nodup

theorem holes_finset (H : Finset ℕ) : (holesList H).toFinset=H := by
  ext i
  simp

theorem reserved_reference (H : Finset ℕ) (m : ℕ) (V : ∀ h∈H,h<m) :
    (holesList H++stream H ∅ 0 m).Perm (descending 0 m) := by
  have F := stream_reserve_perm ∅ m (holesList H) (holes_nodup H)
    (fun a M => ⟨V a ((mem_holesList H a).mp M),by simp⟩)
  rw [holes_finset] at F
  have G : stream ∅ H 0 m=stream H ∅ 0 m := by simp [stream_filter]
  have A : stream ∅ ∅ 0 m=descending 0 m := by simp [stream_filter]
  rw [G,A] at F
  exact List.perm_append_comm.trans F

theorem coverage_iff {p : ℕ} (H : Finset ℕ) (m : ℕ) (B : Fin (p+1) → List Run)
    (V : ∀ h∈H,h<m) (Pos : ∀ i r,r∈B i → r.lo<r.hi) :
    cover m (ledger H B)=true ↔ (List.ofFn (expandGroups B)).flatten.Perm (stream H ∅ 0 m) := by
  have F := reserved_reference H m V
  constructor
  · intro C
    have G := cover_sound _ _ C
    rw [expand_ledger] at G
    exact (List.perm_append_left_iff _).mp (G.trans F.symm)
  · intro P
    apply cover_complete
    · intro r R
      rcases List.mem_append.mp R with A|A
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp A
        change x<x+1
        omega
      · obtain ⟨row,S,T⟩ := List.mem_flatten.mp A
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp S
        exact Pos i r T
    · rw [expand_ledger]
      exact (P.append_left _).trans F

/-- A certificate is checked directly from endpoints, with no replay of the
    allocator and no all-large promise. It also accepts mixed-demand certificates. -/
def packCheck {p : ℕ} (H : Finset ℕ) (m : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) : Bool :=
  (holesList H).all (fun h => decide (h<m)) &&
  decide ((∑ i,D i) ≤ m^2-∑ h∈H, odd h) &&
  cover m (ledger H B) &&
  decide ((∀ i : Fin p, runMass (B i.castSucc)=D i.castSucc) ∧
    runMass (B (Fin.last p))=D (Fin.last p)+(m^2-∑ h∈H, odd h)-∑ i,D i)

theorem packCheck_iff {p : ℕ} (H : Finset ℕ) (m : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run)
    (V : ∀ h∈H,h<m) (Pos : ∀ i r,r∈B i → r.lo<r.hi) :
    packCheck H m D B=true ↔
      (∑ i,D i)≤m^2-∑ h∈H, odd h ∧ ResultOK H m p D (expandGroups B) := by
  have HH : (holesList H).all (fun h => decide (h<m))=true := by
    simpa [List.all_eq_true] using V
  simp only [packCheck,Bool.and_eq_true,decide_eq_true_eq,HH,true_and,
    coverage_iff H m B V Pos,ResultOK,expandGroups,runMass_expand]
  tauto

theorem packCheck_sound {p : ℕ} (H : Finset ℕ) (m : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : packCheck H m D B=true) :
    (∑ i,D i)≤m^2-∑ h∈H, odd h ∧ ResultOK H m p D (expandGroups B) := by
  simp only [packCheck,Bool.and_eq_true,decide_eq_true_eq] at E
  obtain ⟨⟨⟨Hs,W⟩,C⟩,F,L⟩ := E
  have V : ∀ h∈H,h<m := by simpa [List.all_eq_true] using Hs
  have P := cover_sound _ _ C
  rw [expand_ledger] at P
  refine ⟨W, (List.perm_append_left_iff _).mp (P.trans (reserved_reference H m V).symm),?_,?_⟩
  · simpa [expandGroups,runMass_expand] using F
  · simpa [expandGroups,runMass_expand] using L

#print axioms packCheck_iff
#print axioms packCheck_sound

theorem runFit_positive (r : Run) (bs ds : List ℕ) (lots : List Lot)
    (A : runFit r bs=some (lots,ds)) (x : Lot) (X : x∈lots) :
    x.run.lo<x.run.hi := by
  rw [runFit] at A
  split at A
  · rename_i P
    cases E : next r bs with
    | none => rw [E] at A; contradiction
    | some q =>
      obtain ⟨l,cs⟩ := q
      have ⟨U,V,W,_,_,_,_,_⟩ := next_spec r bs l cs E
      simp only [E,dif_pos (And.intro U V)] at A
      cases G : runFit ⟨r.lo,l.run.lo⟩ cs with
      | none => simp [G] at A
      | some s =>
        obtain ⟨ys,final⟩ := s
        rw [G] at A
        have K := Prod.mk.inj (Option.some.inj A)
        have Q : lots=l::ys := K.1.symm
        rw [Q] at X
        rcases List.mem_cons.mp X with rfl|T
        · rwa [W]
        · have J : l.run.lo-r.lo < r.hi-r.lo := by omega
          exact runFit_positive ⟨r.lo,l.run.lo⟩ cs final ys G x T
  · have J : lots=[] := (Prod.mk.inj (Option.some.inj A)).1.symm
    simp [J] at X
termination_by r.hi-r.lo

theorem fitRuns_positive (rs : List Run) (bs ds : List ℕ) (lots : List Lot)
    (A : fitRuns rs bs=some (lots,ds)) (x : Lot) (X : x∈lots) :
    x.run.lo<x.run.hi := by
  induction rs generalizing bs ds lots with
  | nil =>
    have J : lots=[] := (Prod.mk.inj (Option.some.inj A)).1.symm
    simp [J] at X
  | cons r rs ih =>
    rw [fitRuns] at A
    cases E : runFit r bs with
    | none => simp [E] at A
    | some v =>
      obtain ⟨ps,cs⟩ := v
      simp only [E,Bind.bind,Option.bind] at A
      cases G : fitRuns rs cs with
      | none => simp [G] at A
      | some u =>
        obtain ⟨qs,final⟩ := u
        rw [G] at A
        have Y : lots=ps++qs := (Prod.mk.inj (Option.some.inj A)).1.symm
        rw [Y] at X
        rcases List.mem_append.mp X with P|Q
        · exact runFit_positive r bs cs ps E x P
        · exact ih cs final qs G Q

theorem exactCompact_positive (H : Finset ℕ) (p n K m : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : exactCompact H p n K m D=some B) :
    ∀ i r,r∈B i → r.lo<r.hi := by
  unfold exactCompact at E
  cases G : BurningReserve.buildGadgets H n K p with
  | none => simp [G] at E
  | some gs =>
    simp only [G,Bind.bind,Option.bind] at E
    let R := (gs.flatMap BurningReserve.items).toFinset
    let bs := List.ofFn fun i => D i - nominal p K gs i
    cases F : fitRuns (eligibleRuns H R K (m-K)) bs with
    | none =>
      change (fitRuns (eligibleRuns H R K (m-K)) bs).bind _ = some B at E
      rw [F] at E
      contradiction
    | some v =>
      obtain ⟨lots,ds⟩ := v
      change (fitRuns (eligibleRuns H R K (m-K)) bs).bind _ = some B at E
      rw [F] at E
      obtain rfl := Option.some.inj E
      intro i r U
      rcases List.mem_append.mp U with U|U
      · obtain ⟨l,L,rfl⟩ := List.mem_map.mp U
        exact fitRuns_positive _ _ ds lots F l (List.mem_filter.mp L).1
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp U
        change x<x+1
        omega

theorem generated_replays (H : Finset ℕ) (m p : ℕ) (D : Fin (p+1) → ℕ)
    (B : Fin (p+1) → List Run) (E : checkedCompact H m p D=some B) :
    packCheck H m D B=true := by
  have S := (checkedCompact_iff H m p D).mp ⟨B,E⟩
  have Pos : ∀ i r,r∈B i → r.lo<r.hi := by
    simp only [checkedCompact,compactScope_iff,if_pos S,oddCompact] at E
    exact exactCompact_positive _ _ _ _ _ _ _ E
  exact (packCheck_iff H m D B (by simpa only [Finset.subset_iff,Finset.mem_range] using S.1)
    Pos).mpr ⟨S.2.2.2,checkedCompact_valid H m p D B E⟩

#print axioms generated_replays
end BurningPartition.CompactCheck
