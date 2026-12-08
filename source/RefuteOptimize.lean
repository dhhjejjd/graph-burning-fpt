import RefuteDecide
import OwnerView

namespace BurningVerified.Named
open HistoryIO HistoryEngine Symbolic.Refute

structure Candidate where
  rounds : ℕ
  model : ModelCert
  lower : List Proof

def seek (A : RawInput) (H : 0<A.names.size) : ℕ → ℕ → List Proof → Option Candidate
  | 0,_,_ => none
  | fuel+1,k,prior =>
    match solveNamed (withBudget A k) H with
    | .inl M => some ⟨k,M,prior⟩
    | .inr ps => seek A H fuel (k+1) ps

def Prior (A : RawInput) (k : ℕ) (ps : List Proof) : Prop :=
  k=0 ∨ checkNoBurnBox A (k-1) ps=true

theorem checkNoBurnBox_reset (A : RawInput) (b k : ℕ) (ps : List Proof) :
    checkNoBurnBox (withBudget A b) k ps=checkNoBurnBox A k ps := by
  cases A
  rfl

theorem seek_sound (A : RawInput) (H : 0<A.names.size) (fuel k : ℕ) (prior : List Proof)
    (P : Prior A k prior) (c : Candidate) (E : seek A H fuel k prior=some c) :
    k≤c.rounds ∧ c.rounds<k+fuel ∧
      ((withBudget A c.rounds).compress H).compact.accept c.model=true ∧
      Prior A c.rounds c.lower := by
  induction fuel generalizing k prior with
  | zero => contradiction
  | succ fuel ih =>
    have V := solveNamed_valid (withBudget A k) H
    unfold seek at E
    split at E
    · rename_i M S
      rw [S] at V
      injection E with Eq
      subst c
      have K : k<k+(fuel+1) := by omega
      exact ⟨le_refl _,K,V,P⟩
    · rename_i ps S
      rw [S] at V
      have T : checkNoBurnBox A k ps=true := by
        change checkNoBurnBox (withBudget A k) k ps=true at V
        rwa [checkNoBurnBox_reset] at V
      obtain ⟨U,V,W,X⟩ := ih (k+1) ps (Or.inr (by simpa using T)) E
      exact ⟨by omega,by omega,W,X⟩

theorem seek_exists (A : RawInput) (H : 0<A.names.size) (fuel k t : ℕ) (prior : List Proof)
    (B : k≤t) (U : t<k+fuel) (W : burns A t) : ∃ c, seek A H fuel k prior=some c := by
  induction fuel generalizing k prior with
  | zero => omega
  | succ fuel ih =>
    have V := solveNamed_valid (withBudget A k) H
    unfold seek
    split
    · exact ⟨_,rfl⟩
    · rename_i ps E
      rw [E] at V
      have T : checkNoBurnBox A k ps=true := by
        change checkNoBurnBox (withBudget A k) k ps=true at V
        rwa [checkNoBurnBox_reset] at V
      have J : k<t := by
        by_contra! K
        have Eq : t=k := by omega
        exact checkNoBurnBox_sound A k ps T (Eq ▸ W)
      exact ih (k+1) ps (by omega) (by omega)

theorem burns_card (A : RawInput) : burns A A.names.size := by
  obtain ⟨B,L,C⟩ := (checkRaw_iff A.arcs _ _).mp (directIndices_valid A)
  exact ⟨_,B,_,L,C⟩

theorem modelHistory_total_at (A : RawInput) (H : 0<A.names.size) (k : ℕ) (K : k≤A.names.size)
    (M : ModelCert) (R : ((withBudget A k).compress H).compact.accept M=true) :
    ∃ ns, ((withBudget A k).compress H).modelHistory M A.names.size=.ok ns := by
  let B := withBudget A k
  let C := B.compress H
  let P := C.compact
  have Y : (Symbolic.Compact.decode P.net P.m M.branch M.values).isSome=true := by
    apply (Symbolic.Compact.decode_iff_numbered _ _ _ _).mpr
    change P.accept M=true at R
    unfold Symbolic.Compact.IO.Input.accept at R
    split at R
    · contradiction
    · rename_i N J
      exact ⟨N,J,R⟩
  obtain ⟨D,DH⟩ := Option.isSome_iff_exists.mp Y
  apply (Compression.modelHistory_exact C M A.names.size).mpr
  refine ⟨(B.compress_card H).le,D,DH,Or.inr K⟩

/-- Reference optimizer: exhaustive finite search, not a performance
    promise. Its input graph has its budget reset to the safe bound n.
    An intermediate budget is solved by checked finite boxes. -/
def optimizeRaw (A : RawInput) : Except String (List String × List Proof) :=
  if H : 0<A.names.size then
    match seek A H (A.names.size+1) 0 [] with
    | none => .error "internal bounded search failed"
    | some c =>
      (((withBudget A c.rounds).compress H).modelHistory c.model A.names.size).map
        (fun ns => (ns,c.lower))
  else .ok ([],[])

theorem candidate_names_optimal (A : RawInput) (H : 0<A.names.size) (c : Candidate) (K : c.rounds≤A.names.size)
    (P : Prior A c.rounds c.lower) (ns : List String)
    (R : ((withBudget A c.rounds).compress H).modelHistory c.model A.names.size=.ok ns) :
    checkOptimalBox (withBudget A A.names.size) ns c.lower=true := by
  have T := ((withBudget A c.rounds).compress H).modelHistory_valid c.model A.names.size ns R
  obtain ⟨ss,S,U,L,C⟩ := ((withBudget A c.rounds).checkNames_exact ns).mp T
  change A.readNames ns=.ok ss at S
  change ss.length≤c.rounds at U
  have Q : ss.length=c.rounds := by
    by_contra M
    have Z : c.rounds≠0 := by omega
    rcases P with P|N
    · exact Z P
    · exact checkNoBurnBox_sound A _ _ N ⟨ss.length,by omega,stamp 0 [] ss,L,C⟩
  have V : checkRaw A.arcs A.names.size ss=true :=
    (checkRaw_iff _ _ _).mpr ⟨U.trans K,L,C⟩
  change (withBudget A A.names.size).readNames ns=.ok ss at S
  unfold checkOptimalBox
  rw [S]
  change (checkRaw A.arcs A.names.size ss &&
    (match ss.length with
      | 0 => c.lower.isEmpty
      | k+1 => checkNoBurnBox (withBudget A A.names.size) k c.lower)) = true
  rw [V]
  cases E : ss.length with
  | zero =>
    -- A nonempty original graph cannot already be burned by an empty run.
    have S0 : ss=[] := List.length_eq_zero_iff.mp E
    subst ss
    have CG : Burned (withBudget A c.rounds).edge 0 (stamp 0 [] []) ⟨0,H⟩ := C _
    simp [stamp,Burned] at CG
  | succ k =>
    have J : checkNoBurnBox A k c.lower=true := by
      rcases P with Z|N
      · omega
      · simpa [← Q,E] using N
    simp [checkNoBurnBox_reset,J]

theorem optimizeRaw_certified (A : RawInput) :
    ∃ ns ps, optimizeRaw A=.ok (ns,ps) ∧
      checkOptimalBox (withBudget A A.names.size) ns ps=true := by
  by_cases H : 0<A.names.size
  · obtain ⟨c,E⟩ := seek_exists A H (A.names.size+1) 0 A.names.size [] (by omega)
      (by omega) (burns_card A)
    obtain ⟨_,U,M,P⟩ := seek_sound A H (A.names.size+1) 0 [] (Or.inl rfl) c E
    have K : c.rounds≤A.names.size := by omega
    obtain ⟨ns,R⟩ := modelHistory_total_at A H c.rounds K c.model M
    refine ⟨ns,c.lower,?_,candidate_names_optimal A H c K P ns R⟩
    rw [optimizeRaw,dif_pos H,E]
    change Except.map _ (((withBudget A c.rounds).compress H).modelHistory c.model A.names.size) = _
    rw [R]
    rfl
  · have N : A.names.size=0 := by omega
    have V := directIndices_valid A
    have Z : directIndices A=[] := by simp [directIndices,H]
    rw [Z] at V
    refine ⟨[],[],by simp [optimizeRaw,H],?_⟩
    have X : (withBudget A A.names.size).readNames []=.ok [] := rfl
    unfold checkOptimalBox
    rw [X]
    change (checkRaw A.arcs A.names.size [] && true)=true
    simp [V]

#print axioms seek_sound
#print axioms modelHistory_total_at
#print axioms optimizeRaw_certified
end BurningVerified.Named
