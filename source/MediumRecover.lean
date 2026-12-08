import MediumExact

namespace BurningBand
open scoped BigOperators

def freePos (H : Finset ℕ) (n : ℕ) : Option ℕ :=
  (List.range n).find? fun x => decide (x∉H)

theorem freePos_ok {H : Finset ℕ} {n x : ℕ} (E : freePos H n=some x) :
    x<n ∧ x∉H := by
  have A := List.mem_of_find?_eq_some E
  have B := List.find?_some E
  exact ⟨List.mem_range.mp A,by simpa using B⟩

theorem freePos_returns {H : Finset ℕ} {n : ℕ} (A : H.card<n) :
    ∃ x, freePos H n=some x := by
  obtain ⟨x,X,N⟩ := missing_below H n A
  have S : (freePos H n).isSome := by
    rw [freePos,List.isSome_find?]
    exact List.any_eq_true.mpr ⟨x,List.mem_range.mpr X,by simp [N]⟩
  exact Option.isSome_iff_exists.mp S

def pairPos (H : Finset ℕ) (B : ℕ) : Option ℕ :=
  freePos (H ∪ H.image (B-·)) (2*H.card+1)

theorem pairPos_ok {H : Finset ℕ} {B a : ℕ} (wide : 4*H.card+1≤B)
    (E : pairPos H B=some a) :
    a<B-a ∧ a+(B-a)=B ∧ a∉H ∧ B-a∉H := by
  obtain ⟨A,N⟩ := freePos_ok E
  refine ⟨by omega,by omega,fun K => N (Finset.mem_union_left _ K),?_⟩
  intro K
  apply N
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,K,by omega⟩)

theorem pairPos_returns (H : Finset ℕ) (B : ℕ) : ∃ a, pairPos H B=some a := by
  apply freePos_returns
  have E := Finset.card_union_le H (H.image (B-·))
  have A : (H.image (B-·)).card≤H.card := Finset.card_image_le
  omega

def mediumBin (H : Finset ℕ) (d : ℕ) : Option (Finset ℕ) := do
  if d%2=0 then
    let B := d/2-1
    let a ← pairPos H B
    pure {a,B-a}
  else
    let r ← freePos H (H.card+1)
    let B := d/2-1-r
    let a ← pairPos (insert r H) B
    pure {r,a,B-a}

theorem mediumBin_returns (H : Finset ℕ) (d : ℕ) : ∃ A, mediumBin H d=some A := by
  by_cases X : d%2=0
  · obtain ⟨a,E⟩ := pairPos_returns H (d/2-1)
    exact ⟨{a,d/2-1-a},by simp [mediumBin,X,E]⟩
  · obtain ⟨r,R⟩ := freePos_returns (H:=H) (n:=H.card+1) (by omega)
    obtain ⟨a,E⟩ := pairPos_returns (insert r H) (d/2-1-r)
    exact ⟨{r,a,d/2-1-r-a},by simp [mediumBin,X,R,E]⟩

theorem mediumBin_valid {H : Finset ℕ} {d m : ℕ} {F : Finset ℕ}
    (low : 16*(H.card+1)≤d) (high : d<m) (E : mediumBin H d=some F) :
    (∀ r∈F,r<m ∧ r∉H) ∧ F.card≤3 ∧ mass F=d := by
  by_cases X : d%2=0
  · simp only [mediumBin,if_pos X] at E
    let B := d/2-1
    cases P : pairPos H B with
    | none => rw [P] at E; contradiction
    | some a =>
      have ⟨L,J,Na,Nb⟩ := pairPos_ok (by dsimp [B]; omega) P
      rw [P] at E
      obtain rfl := Option.some.inj E
      have Z : a≠B-a := Nat.ne_of_lt L
      refine ⟨?_,by
        have A := Finset.card_insert_le a ({B-a} : Finset ℕ)
        exact A.trans (by simp),?_⟩
      · intro i I
        simp only [Finset.mem_insert,Finset.mem_singleton] at I
        have M : B< m := by dsimp [B]; omega
        rcases I with rfl|rfl
        · exact ⟨by omega,Na⟩
        · exact ⟨by omega,Nb⟩
      · rw [mass,Finset.sum_insert (by simpa using Z),Finset.sum_singleton]
        unfold wt
        dsimp [B] at J
        omega
  · simp only [mediumBin,if_neg X] at E
    cases P : freePos H (H.card+1) with
    | none => rw [P] at E; contradiction
    | some r =>
      obtain ⟨R,N⟩ := freePos_ok P
      have C : (insert r H).card=H.card+1 := Finset.card_insert_of_notMem N
      let B := d/2-1-r
      rw [P] at E
      dsimp only [Bind.bind,Option.bind] at E
      cases J : pairPos (insert r H) B with
      | none => rw [J] at E; contradiction
      | some a =>
        have ⟨L,K,Na,Nb⟩ := pairPos_ok (by rw [C]; dsimp [B]; omega) J
        rw [J] at E
        obtain rfl := Option.some.inj E
        have Z : a≠B-a := Nat.ne_of_lt L
        have Nr : r∉({a,B-a} : Finset ℕ) := by
          intro M
          simp only [Finset.mem_insert,Finset.mem_singleton] at M
          rcases M with U|U
          · rw [← U] at Na; exact Na (Finset.mem_insert_self _ _)
          · rw [← U] at Nb; exact Nb (Finset.mem_insert_self _ _)
        refine ⟨?_,by rw [Finset.card_insert_of_notMem Nr]; simp [Z],?_⟩
        · intro i I
          simp only [Finset.mem_insert,Finset.mem_singleton] at I
          have M : B<m := by dsimp [B]; omega
          rcases I with rfl|rfl|rfl
          · exact ⟨by omega,N⟩
          · exact ⟨by omega,fun A => Na (Finset.mem_insert_of_mem A)⟩
          · exact ⟨by omega,fun A => Nb (Finset.mem_insert_of_mem A)⟩
        · rw [mass,Finset.sum_insert Nr,Finset.sum_insert (by simpa using Z),Finset.sum_singleton]
          unfold wt
          dsimp [B] at K
          omega

#print axioms mediumBin_returns
#print axioms mediumBin_valid
end BurningBand
