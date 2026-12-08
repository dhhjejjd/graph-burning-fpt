import DimRefute
set_option maxHeartbeats 2200000

namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

/-- Score compares integer slice counts first, exact rational widths second.
    Missing (unbounded) scores are worse than any finite score. -/
abbrev Score := Option (ℕ × ℚ)

def scoreLE : Score → Score → Bool
  | _,none => true
  | none,some _ => false
  | some (k,w),some (l,v) => decide (k<l ∨ k=l ∧ w≤v)

theorem score_refl (s : Score) : scoreLE s s=true := by
  cases s with
  | none => rfl
  | some s => rcases s with ⟨k,w⟩; simp [scoreLE]

theorem score_total (s t : Score) :
    scoreLE s t=true ∨ scoreLE t s=true := by
  rcases s with _|⟨k,w⟩ <;> rcases t with _|⟨l,v⟩ <;> simp [scoreLE]
  rcases lt_trichotomy k l with H|H|H
  · exact Or.inl (Or.inl H)
  · subst l
    rcases le_total w v with H|H
    · exact Or.inl (Or.inr ⟨rfl,H⟩)
    · exact Or.inr (Or.inr ⟨rfl,H⟩)
  · exact Or.inr (Or.inl H)

theorem score_trans (s t u : Score) (E : scoreLE s t=true) (F : scoreLE t u=true) :
    scoreLE s u=true := by
  rcases s with _|⟨k,w⟩ <;> rcases t with _|⟨l,v⟩ <;> rcases u with _|⟨m,x⟩ <;>
    simp_all [scoreLE]
  rcases E with E|⟨rfl,E⟩ <;> rcases F with F|⟨rfl,F⟩
  · exact Or.inl (E.trans F)
  · exact Or.inl E
  · exact Or.inl F
  · exact Or.inr ⟨rfl,E.trans F⟩

def bandScore (B : RationalBand) : Score :=
  if B.empty then some (0,0)
  else match B.lower,B.upper with
    | some l,some u => some (windowCount (ceilR l) u.floor,u-l)
    | _,_ => none

theorem bandScore_bounded (B : RationalBand) (l u : ℚ)
    (E : B.empty=false) (L : B.lower=some l) (U : B.upper=some u) :
    bandScore B=some (windowCount (ceilR l) u.floor,u-l) := by
  simp [bandScore,E,L,U]

def normalBand {n : ℕ} (base : List Row) (a : Fin (n+1)→ℤ) : RationalBand :=
  directionBand ⟨n+1,base⟩ (denseTerms a)

def normalScore {n : ℕ} (base : List Row) (a : Fin (n+1)→ℤ) : Score :=
  bandScore (normalBand base a)

def axisAt {n : ℕ} (j : Fin (n+1)) (i : Fin (n+1)) : ℤ := if i=j then 1 else 0

theorem axisAt_primitive {n : ℕ} (j : Fin (n+1)) : divisor (axisAt j)=1 := by
  have D := divisor_dvd_coeff (axisAt j) j
  have H : ((divisor (axisAt j):ℕ):ℤ)∣(1:ℤ) := by simpa [axisAt] using D
  exact Nat.dvd_one.mp (by exact_mod_cast H)

def rowCandidate (n : ℕ) (r : Row) : Option (Fin (n+1)→ℤ) :=
  let a := coeffOf (n+1) r.terms
  if (List.finRange (n+1)).any (fun i=>decide (a i≠0)) then some (primitiveNormal a) else none

theorem rowCandidate_some (n : ℕ) (r : Row) (i : Fin (n+1))
    (H : coeffOf (n+1) r.terms i≠0) :
    rowCandidate n r=some (primitiveNormal (coeffOf (n+1) r.terms)) := by
  have E : (List.finRange (n+1)).any (fun j=>decide (coeffOf (n+1) r.terms j≠0))=true :=
    List.any_eq_true.mpr ⟨i,List.mem_finRange _,decide_eq_true H⟩
  unfold rowCandidate
  dsimp only
  rw [if_pos E]

theorem rowCandidate_primitive (n : ℕ) (r : Row) (a : Fin (n+1)→ℤ)
    (E : rowCandidate n r=some a) : divisor a=1 := by
  unfold rowCandidate at E
  dsimp only at E
  split at E
  · rename_i H
    cases E
    obtain ⟨i,_,D⟩ := List.any_eq_true.mp H
    exact primitiveNormal_primitive _ ⟨i,of_decide_eq_true D⟩
  · contradiction

def candidates (n : ℕ) (base : List Row) : List (Fin (n+1)→ℤ) :=
  (base.filterMap (rowCandidate n)) ++ (List.finRange (n+1)).map axisAt

theorem candidates_primitive (n : ℕ) (base : List Row) (a : Fin (n+1)→ℤ)
    (A : a∈candidates n base) : divisor a=1 := by
  rcases List.mem_append.mp A with H|H
  · obtain ⟨r,_,E⟩ := List.mem_filterMap.mp H
    exact rowCandidate_primitive _ _ _ E
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp H
    exact axisAt_primitive j

/-- Scores are carried with the incumbent so each candidate is projected
    just once during this fold (duplicates in the input list are allowed). -/
def bestBy {α : Type} (score : α→Score) (best : α×Score) : List α→α×Score
  | [] => best
  | a::as =>
    let s := score a
    bestBy score (if scoreLE s best.2 then (a,s) else best) as

theorem bestBy_spec {α : Type} (score : α→Score) (best : α) (as : List α) :
    let r := bestBy score (best,score best) as
    r.1∈best::as ∧ r.2=score r.1 ∧ ∀ x∈best::as,scoreLE r.2 (score x)=true := by
  induction as generalizing best with
  | nil => simp [bestBy,score_refl]
  | cons a as ih =>
    by_cases E : scoreLE (score a) (score best)=true
    · have H := ih a
      simp only [bestBy,if_pos E]
      refine ⟨List.mem_cons_of_mem _ H.1,H.2.1,?_⟩
      intro x X
      rcases List.mem_cons.mp X with rfl|X
      · exact score_trans _ _ _ (H.2.2 _ (by simp)) E
      · exact H.2.2 _ X
    · have H := ih best
      have G := (score_total (score a) (score best)).resolve_left E
      simp only [bestBy,if_neg E]
      refine ⟨?_,H.2.1,?_⟩
      · rcases List.mem_cons.mp H.1 with D|D
        · exact List.mem_cons.mpr (Or.inl D)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ D)
      · intro x X
        rcases List.mem_cons.mp X with rfl|X
        · exact H.2.2 _ (by simp)
        · rcases List.mem_cons.mp X with rfl|X
          · exact score_trans _ _ _ (H.2.2 _ (by simp)) G
          · exact H.2.2 _ (List.mem_cons_of_mem _ X)

def adaptive (n : ℕ) (base : List Row) : Fin (n+1)→ℤ :=
  (bestBy (normalScore base) (firstAxis n base,normalScore base (firstAxis n base))
    (candidates n base)).1

theorem adaptive_primitive (n : ℕ) (base : List Row) : divisor (adaptive n base)=1 := by
  rcases List.mem_cons.mp (bestBy_spec (normalScore base) (firstAxis n base) (candidates n base)).1 with E|H
  · change adaptive n base=firstAxis n base at E
    rw [E]
    exact firstAxis_primitive _ _
  · exact candidates_primitive _ _ _ H

theorem adaptive_optimal (n : ℕ) (base : List Row) (a : Fin (n+1)→ℤ)
    (H : a∈firstAxis n base::candidates n base) :
    scoreLE (normalScore base (adaptive n base)) (normalScore base a)=true := by
  have E := bestBy_spec (normalScore base) (firstAxis n base) (candidates n base)
  simpa only [E.2.1,adaptive] using E.2.2 a H

def adaptiveProof (A : Numbered) : Option Proof := proveDim adaptive A.width A.rows

theorem adaptiveProof_sound (A : Numbered) (p : Proof) (H : adaptiveProof A=some p) :
    checkNumbered A p=true :=
  proveDim_sound adaptive A.width A.rows p H

theorem adaptiveProof_exact (A : Numbered) (W : wellScoped A.width A.rows)
    (B : BoundedRelaxation A) :
    (∃ p,adaptiveProof A=some p) ↔ ¬∃ xs,check A xs=true := by
  constructor
  · rintro ⟨p,P⟩
    exact checkNumbered_sound A p (adaptiveProof_sound A p P)
  · intro H
    exact proveDim_complete adaptive adaptive_primitive _ _ W B H

#print axioms adaptive_optimal
#print axioms adaptiveProof_exact
end BurningVerified.Symbolic.Refute.Transport
