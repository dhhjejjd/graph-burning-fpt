import BatchFit
import Mathlib.Data.List.Sort

namespace BurningOrdinary.Batch

def expandRuns (rs : List Run) : List ℕ := rs.flatMap Run.expand
def expandLots (ps : List Lot) : List (ℕ × ℕ) := ps.flatMap Lot.expand

def Spaced (rs : List Run) : Prop := rs.Pairwise (fun r s => s.hi≤r.lo)

def hit (h : ℕ) (r : Run) : Prop := r.lo≤h ∧ h<r.hi

instance (h : ℕ) (r : Run) : Decidable (hit h r) :=
  inferInstanceAs (Decidable (r.lo≤h ∧ h<r.hi))

/-- Delete a single index, preserving descending order, without traversing a
    run. The first hit suffices on a spaced list. Empty pieces are allowed. -/
def editHole (h : ℕ) : List Run → List Run
  | [] => []
  | r::rs => if hit h r then ⟨h+1,r.hi⟩::⟨r.lo,h⟩::rs else r::editHole h rs

theorem edit_inside (h : ℕ) (rs : List Run) (s : Run) (M : s∈editHole h rs) :
    ∃ r∈rs, r.lo≤s.lo ∧ s.hi≤r.hi := by
  induction rs with
  | nil => simp [editHole] at M
  | cons r rs ih =>
    by_cases H : hit h r
    · simp only [editHole,if_pos H,List.mem_cons] at M
      rcases M with rfl|rfl|M
      · exact ⟨r,by simp,by change r.lo≤h+1; unfold hit at H; omega,le_rfl⟩
      · exact ⟨r,by simp,le_rfl,by change h≤r.hi; unfold hit at H; omega⟩
      · exact ⟨s,by simp [M],le_rfl,le_rfl⟩
    · simp only [editHole,if_neg H,List.mem_cons] at M
      rcases M with rfl|M
      · exact ⟨s,by simp,le_rfl,le_rfl⟩
      · obtain ⟨u,U,J,K⟩ := ih M
        exact ⟨u,by simp [U],J,K⟩

theorem edit_spaced (h : ℕ) (rs : List Run) (W : Spaced rs) :
    Spaced (editHole h rs) := by
  induction rs with
  | nil => exact W
  | cons r rs ih =>
    have ⟨A,B⟩ := List.pairwise_cons.mp W
    by_cases H : hit h r
    · simp only [editHole,if_pos H,Spaced,List.pairwise_cons]
      refine ⟨?_,A,B⟩
      intro u U
      rcases List.mem_cons.mp U with rfl|M
      · simp
      · exact le_trans (A u M) (by unfold hit at H; omega)
    · simp only [editHole,if_neg H,Spaced,List.pairwise_cons]
      refine ⟨?_,ih B⟩
      intro u U
      obtain ⟨v,M,_,T⟩ := edit_inside _ _ _ U
      exact T.trans (A v M)

theorem edit_len (h : ℕ) (rs : List Run) : (editHole h rs).length≤rs.length+1 := by
  induction rs with
  | nil => simp [editHole]
  | cons r rs ih =>
    by_cases H : hit h r <;> simp [editHole,H] <;> omega

theorem expand_hole (r : Run) (h : ℕ) (H : hit h r) :
    r.expand.filter (fun x => decide (x≠h)) =
    (Run.mk (h+1) r.hi).expand ++ (Run.mk r.lo h).expand := by
  have A : r.lo≤h := H.1
  have T : h+1≤r.hi := H.2
  obtain ⟨a,b⟩ := r
  change a≤h at A
  change h+1≤b at T
  rw [expand_split a (h+1) b (by omega) T,expand_split a h (h+1) A (by omega)]
  have U : (Run.mk h (h+1)).expand=[h] := by simp [Run.expand,descending]
  rw [U]
  have upper : ((Run.mk (h+1) b).expand.filter (fun x => decide (x≠h)))=(Run.mk (h+1) b).expand := by
    apply List.filter_eq_self.mpr
    intro x X
    have Y := (expand_mem _ _).mp X
    exact decide_eq_true (by change h+1≤x ∧ x<b at Y; omega)
  have lower : ((Run.mk a h).expand.filter (fun x => decide (x≠h)))=(Run.mk a h).expand := by
    apply List.filter_eq_self.mpr
    intro x X
    have Y := (expand_mem _ _).mp X
    exact decide_eq_true (by change a≤x ∧ x<h at Y; omega)
  rw [List.filter_append,List.filter_append,upper,lower]
  simp

theorem edit_exact (h : ℕ) (rs : List Run) (W : Spaced rs) :
    expandRuns (editHole h rs)=(expandRuns rs).filter (fun x => decide (x≠h)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ⟨A,B⟩ := List.pairwise_cons.mp W
    have step := ih B
    by_cases H : hit h r
    · have R : (expandRuns rs).filter (fun x => decide (x≠h))=expandRuns rs := by
        apply List.filter_eq_self.mpr
        intro x X
        obtain ⟨v,V,M⟩ := List.mem_flatMap.mp X
        have T := (expand_mem v x).mp M
        have Y := A v V
        exact decide_eq_true (by unfold hit at H; omega)
      rw [editHole,if_pos H]
      change (Run.mk (h+1) r.hi).expand ++ ((Run.mk r.lo h).expand ++ expandRuns rs) = ((r.expand ++ expandRuns rs).filter _)
      rw [List.filter_append,expand_hole r h H,R,List.append_assoc]
    · have X : r.expand.filter (fun x => decide (x≠h))=r.expand := by
        apply List.filter_eq_self.mpr
        intro x xM
        have U := (expand_mem r x).mp xM
        exact decide_eq_true (fun E => H (E ▸ U))
      simp only [editHole,if_neg H,expandRuns,List.flatMap_cons,List.filter_append,X]
      exact congrArg (r.expand++·) step

def cutHoles (rs : List Run) : List ℕ → List Run
  | [] => rs
  | h::hs => cutHoles (editHole h rs) hs

theorem cutHoles_len (rs : List Run) (hs : List ℕ) :
    (cutHoles rs hs).length≤rs.length+hs.length := by
  induction hs generalizing rs with
  | nil => simp [cutHoles]
  | cons h hs ih =>
    have A := ih (editHole h rs)
    have B := edit_len h rs
    simp only [cutHoles,List.length_cons]
    omega

theorem cutHoles_exact (rs : List Run) (hs : List ℕ) (W : Spaced rs) :
    expandRuns (cutHoles rs hs)=(expandRuns rs).filter (fun x => decide (x∉hs)) := by
  induction hs generalizing rs with
  | nil => simp [cutHoles]
  | cons h hs ih =>
    rw [cutHoles,ih _ (edit_spaced h rs W),edit_exact h rs W,List.filter_filter]
    apply congrArg (fun f : ℕ → Bool => (expandRuns rs).filter f)
    funext x
    by_cases E : x=h <;> simp [E,List.mem_cons]

def sortedHoles (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.mergeSort · (fun a b => a≤b)) (fun _ _ h =>
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise'
      (r := (·≤·)) (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _))

theorem sortedHoles_val (s : Multiset ℕ) : (↑(sortedHoles s) : Multiset ℕ)=s :=
  Quot.inductionOn s (fun _ => Quot.sound (List.mergeSort_perm _ _))

def holesList (H : Finset ℕ) : List ℕ := sortedHoles H.val

@[simp] theorem mem_holesList (H : Finset ℕ) (x : ℕ) : x∈holesList H ↔ x∈H := by
  rw [← Multiset.mem_coe,holesList,sortedHoles_val]
  rfl

@[simp] theorem holesList_length (H : Finset ℕ) : (holesList H).length=H.card := by
  have X := congrArg Multiset.card (sortedHoles_val H.val)
  simpa [holesList] using X

def eligibleRuns (H R : Finset ℕ) (a n : ℕ) : List Run :=
  cutHoles [⟨a,a+n⟩] (holesList H++holesList R)

theorem eligibleRuns_len (H R : Finset ℕ) (a n : ℕ) :
    (eligibleRuns H R a n).length≤H.card+R.card+1 := by
  have E := cutHoles_len [⟨a,a+n⟩] (holesList H++holesList R)
  simp [eligibleRuns] at E ⊢
  omega

theorem stream_filter (H R : Finset ℕ) (a n : ℕ) :
    stream H R a n = (descending a n).filter (fun x => decide (x∉H ∧ x∉R)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases X : a+n∈H ∨ a+n∈R
    · have Y : ¬(a+n∉H ∧ a+n∉R) := by tauto
      simp [stream,descending,X,Y,ih]
    · simp [stream,descending,X,not_or.mp X,ih]

theorem eligibleRuns_exact (H R : Finset ℕ) (a n : ℕ) :
    expandRuns (eligibleRuns H R a n)=stream H R a n := by
  rw [eligibleRuns,cutHoles_exact _ _ (by simp [Spaced]),stream_filter]
  simp only [expandRuns,List.flatMap_cons,List.flatMap_nil,List.append_nil,Run.expand]
  rw [show a+n-a=n by omega]
  simp

/-- No radius-sized list is allocated by this recursion. Each call emits a
    square-sum batch and strictly reduces the unread endpoint. -/
def runFit (r : Run) (bs : List ℕ) : Option (List Lot × List ℕ) :=
  if r.lo<r.hi then
    match next r bs with
    | none => none
    | some (p,cs) =>
      if P : r.lo≤p.run.lo ∧ p.run.lo<r.hi then
        (runFit ⟨r.lo,p.run.lo⟩ cs).map (fun (ps,ds) => (p::ps,ds))
      else none
  else some ([],bs)
termination_by r.hi-r.lo
decreasing_by simp_wf; omega

set_option maxHeartbeats 1000000 in
theorem runFit_exact (r : Run) (bs : List ℕ) :
    (runFit r bs).map (fun (ps,ds) => (expandLots ps,ds)) = largeGroups odd r.expand bs := by
  rw [runFit]
  by_cases G : r.lo<r.hi
  · simp only [if_pos G]
    cases E : next r bs with
    | none =>
      have N := next_none r bs G E
      obtain ⟨a,h⟩ := r
      change a<h at G
      rw [expand_split a (h-1) h (by omega) (by omega)]
      have one : (Run.mk (h-1) h).expand=[h-1] := by
        simp [Run.expand,show h-(h-1)=1 by omega,descending]
      simp [one,largeGroups,N]
    | some p =>
      obtain ⟨lot,cs⟩ := p
      obtain ⟨A,B,C,_,_,_,D,_⟩ := next_spec r bs lot cs E
      have I := runFit_exact ⟨r.lo,lot.run.lo⟩ cs
      have Q : r.expand = lot.run.expand ++ (Run.mk r.lo lot.run.lo).expand := by
        obtain ⟨a,h⟩ := r
        obtain ⟨⟨l,u⟩,i⟩ := lot
        change u=h at C
        subst u
        exact expand_split a l h A (Nat.le_of_lt B)
      rw [Q,largeGroups_append,D]
      simp only [dif_pos (And.intro A B),Option.bind]
      rw [← I]
      cases rr : runFit ⟨r.lo,lot.run.lo⟩ cs with
      | none => simp
      | some data => cases data; simp [expandLots]
  · have H : r.expand=[] := expand_empty _ _ (by omega)
    simp [G,H,expandLots,largeGroups]
termination_by r.hi-r.lo
decreasing_by simp_wf; omega

def fitRuns : List Run → List ℕ → Option (List Lot × List ℕ)
  | [], bs => some ([],bs)
  | r::rs, bs => do
    let (p,cs) ← runFit r bs
    let (q,ds) ← fitRuns rs cs
    pure (p++q,ds)

theorem fitRuns_exact (rs : List Run) (bs : List ℕ) :
    (fitRuns rs bs).map (fun (ps,ds) => (expandLots ps,ds)) =
      largeGroups odd (expandRuns rs) bs := by
  induction rs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    simp only [fitRuns,expandRuns,List.flatMap_cons,largeGroups_append,← runFit_exact]
    cases E : runFit r bs with
    | none => rfl
    | some a =>
      obtain ⟨p,cs⟩ := a
      simp only [Bind.bind,Pure.pure,Option.bind,Option.map]
      have J := ih cs
      change _ = largeGroups odd (List.flatMap Run.expand rs) cs at J
      rw [← J]
      cases F : fitRuns rs cs with
      | none => rfl
      | some b =>
        obtain ⟨q,ds⟩ := b
        simp [expandLots,List.flatMap_append]

#print axioms cutHoles_exact
#print axioms eligibleRuns_len
#print axioms eligibleRuns_exact
#print axioms fitRuns_exact
end BurningOrdinary.Batch
