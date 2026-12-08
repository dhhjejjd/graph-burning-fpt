import BandTail

namespace BurningBand
open scoped BigOperators

theorem missing_below (F : Finset ℕ) (n : ℕ) (N : F.card<n) :
    ∃ a<n, a∉F := by
  by_contra! H
  have L := Finset.card_le_card (show Finset.range n ⊆ F from fun a A => H a (Finset.mem_range.mp A))
  rw [Finset.card_range] at L
  omega

theorem exact_pair (H : Finset ℕ) (B : ℕ) (wide : 4*H.card+1≤B) :
    ∃ a b, a<b ∧ a+b=B ∧ a∉H ∧ b∉H := by
  let bad := H ∪ H.image (fun b => B-b)
  have L : bad.card < 2*H.card+1 :=
    (Finset.card_union_le _ _).trans_lt (by
      have X : (H.image (fun b => B-b)).card≤H.card := Finset.card_image_le
      omega)
  obtain ⟨a,A,N⟩ := missing_below bad _ L
  let b := B-a
  refine ⟨a,b,by dsimp [b]; omega,by dsimp [b]; omega,
    fun K => N (Finset.mem_union_left _ K),?_⟩
  intro K
  apply N
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨b,K,by dsimp [b]; omega⟩

theorem exact_medium (H : Finset ℕ) (d m : ℕ) (lo : 16*(H.card+1)≤d) (hi : d<m) :
    ∃ F : Finset ℕ, (∀ r∈F, r<m ∧ r∉H) ∧ F.card≤3 ∧ mass F=d := by
  by_cases parity : d%2=0
  · obtain ⟨a,b,A,K,ah,bh⟩ := exact_pair H (d/2-1) (by omega)
    have N : a≠b := Nat.ne_of_lt A
    refine ⟨{a,b},?_,?_,?_⟩
    · intro r R
      simp only [Finset.mem_insert,Finset.mem_singleton] at R
      rcases R with rfl | rfl
      · exact ⟨by omega,ah⟩
      · exact ⟨by omega,bh⟩
    · simp [N]
    · rw [mass,Finset.sum_insert (by simpa using N),Finset.sum_singleton]
      simp only [wt]
      omega
  · obtain ⟨r,R,rh⟩ := missing_below H (H.card+1) (by omega)
    have X : (insert r H).card = H.card+1 := Finset.card_insert_of_notMem rh
    obtain ⟨a,b,A,K,ah,bh⟩ := exact_pair (insert r H) (d/2-1-r) (by rw [X]; omega)
    have N : a≠b := Nat.ne_of_lt A
    have V : r∉({a,b} : Finset ℕ) := by
      intro M
      rcases Finset.mem_insert.mp M with rfl | M
      · exact ah (Finset.mem_insert_self _ _)
      · obtain rfl := Finset.mem_singleton.mp M
        exact bh (Finset.mem_insert_self _ _)
    refine ⟨insert r {a,b},?_,?_,?_⟩
    · intro z Z
      simp only [Finset.mem_insert,Finset.mem_singleton] at Z
      rcases Z with rfl | rfl | rfl
      · exact ⟨by omega,rh⟩
      · exact ⟨by omega,fun J => ah (Finset.mem_insert_of_mem J)⟩
      · exact ⟨by omega,fun J => bh (Finset.mem_insert_of_mem J)⟩
    · rw [Finset.card_insert_of_notMem V]
      simp [N]
    · rw [mass,Finset.sum_insert V,Finset.sum_insert (by simpa using N),Finset.sum_singleton]
      simp only [wt]
      omega

#print axioms exact_pair
#print axioms exact_medium

end BurningBand

namespace BurningVerified.CapacityList
open BurningBand

theorem medium_bin {m Q : ℕ} (S : RSet m) (d : ℕ) (holes : S.card≤Q)
    (lo : 16*(Q+1)≤d) (hi : d<m) :
    ∃ A : RSet m, Disjoint A S ∧ A.card≤3 ∧ mass A=d := by
  have C : (asNat S).card = S.card := Finset.card_map _
  obtain ⟨F,U,W,M⟩ := exact_medium (asNat S) d m (by omega) hi
  let A : RSet m := asFin F
  have E : asNat A=F := asNat_asFin F (fun r R => (U r R).1)
  have J : (asNat A).card=A.card := Finset.card_map _
  refine ⟨A,?_,by rw [E] at J; exact J ▸ W,?_⟩
  · apply (Finset.disjoint_map Fin.valEmbedding).mp
    change Disjoint (asNat A) (asNat S)
    rw [E]
    exact Finset.disjoint_left.mpr (fun r R => (U r R).2)
  · rw [← mass_asNat A,E,M]

/-- Exact medium bins consume at most three new holes each. The returned
    continuation can attach any disjoint feasible suffix. -/
theorem medium_list {m Q : ℕ} (S : RSet m) (ds : List ℕ)
    (room : S.card+3*ds.length≤Q) (bounds : ∀ d∈ds, 16*(Q+1)≤d ∧ d<m) :
    ∃ T : RSet m, T.card≤S.card+3*ds.length ∧ mass T=mass S+ds.sum ∧
      ∀ tail, Fit T tail → Fit S (ds++tail) := by
  induction ds generalizing S with
  | nil => exact ⟨S,by simp,by simp,fun _ X => X⟩
  | cons d ds ih =>
    have H := bounds d (List.mem_cons_self)
    obtain ⟨A,J,C,E⟩ := medium_bin S d (by omega) H.1 H.2
    have K := Finset.card_union_le S A
    have L : (S∪A).card+3*ds.length≤Q := by simp only [List.length_cons] at room; omega
    obtain ⟨T,U,M,F⟩ := ih (S∪A) L (fun e He => bounds e (List.mem_cons_of_mem _ He))
    refine ⟨T,?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · rw [M,mass_union J.symm,E,List.sum_cons,Nat.add_assoc]
    · intro tail proof
      exact .cons J E.symm.le (F tail proof)

#print axioms medium_bin
#print axioms medium_list

end BurningVerified.CapacityList
