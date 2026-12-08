import RefutePropagation

namespace BurningVerified.Symbolic.Refute

theorem closes_of (r : Row) (B : r.rhs<0) (H : ∀ v : ℕ → ℤ, dot v r.terms=0) :
    closes r=true := by
  unfold closes
  simp only [Bool.and_eq_true,decide_eq_true_eq,B,true_and,List.all_eq_true]
  intro t T
  rw [← present_basis _ (keys_normal_nodup _) t T,dot_normalize,H]

theorem mono_coeff (ts : Terms) (j : ℕ) (a : ℤ)
    (H : ∀ v : ℕ → ℤ, dot v ts=a*v j)
    (t : Term ℕ) (T : t∈normalize ts) : t.2=0 ∨ t=(j,a) := by
  have K := (present_basis _ (keys_normal_nodup _) t T).symm.trans
    ((dot_normalize (basis t.1) ts).trans (H (basis t.1)))
  by_cases E : j=t.1
  · exact Or.inr (Prod.ext E.symm (by simpa [basis,E] using K))
  · exact Or.inl (by simpa [basis,E] using K)

def unitSign (a : ℤ) : ℤ := if 0<a then 1 else -1

theorem unitSign_abs (a : ℤ) : (a.natAbs:ℤ)*unitSign a=a := by
  by_cases H : 0<a
  · simp [unitSign,H,Int.natAbs_of_nonneg (le_of_lt H)]
  · simp [unitSign,H,Int.ofNat_natAbs_of_nonpos (le_of_not_gt H)]

theorem round_mono_exact (r : Row) (j : ℕ) (a : ℤ) (A : a≠0)
    (H : ∀ v : ℕ → ℤ, dot v r.terms=a*v j) :
    ∃ q, roundRow a.natAbs r=some q ∧
      q.rhs=r.rhs/(a.natAbs:ℤ) ∧ compactTerms q.terms=[(j,unitSign a)] := by
  let k : ℤ := a.natAbs
  have K : 0<a.natAbs := Int.natAbs_pos.mpr A
  have KP : 0<k := Int.natCast_pos.mpr K
  have F (t : Term ℕ) (T : t∈normalize r.terms) : t.2%k=0 := by
    rcases mono_coeff _ j a H t T with C|C
    · simp [C]
    · rw [C]
      change a%k=0
      exact Int.emod_eq_zero_of_dvd ⟨unitSign a,(unitSign_abs a).symm⟩
  let q : Row := ⟨divTerms k (normalize r.terms),r.rhs/k⟩
  refine ⟨q,?_,rfl,?_⟩
  · have Z : (normalize r.terms).all (fun t => decide (t.2 % (↑a.natAbs:ℤ)=0))=true :=
      List.all_eq_true.mpr fun t T => decide_eq_true (F t T)
    have W : (decide (a.natAbs>0) && (normalize r.terms).all
        (fun t => decide (t.2 % (↑a.natAbs:ℤ)=0)))=true := by simp only [K,decide_true,Z,Bool.and_self]
    unfold roundRow
    dsimp only
    rw [if_pos W]
  · apply compact_mono _ _ _ (by unfold unitSign; split <;> decide)
    intro v
    apply mul_right_cancel₀ (ne_of_gt KP)
    change dot v (divTerms k (normalize r.terms))*k = (unitSign a*v j)*k
    rw [dot_divTerms _ _ _ F,dot_normalize,H]
    change a*v j=(unitSign a*v j)*(a.natAbs:ℤ)
    rw (occs := [1]) [← unitSign_abs a]
    ring

theorem cancelling_total (rs : List Row) (guide : Guide) (ts : Terms)
    (G : ∀ t∈ts, t.2≠0 → ∃ l u b, guide t.1=some (l,u) ∧
      readUnit rs t.1 (if 0<t.2 then -1 else 1) (if 0<t.2 then l else u)=some b) :
    ∃ z, cancelling rs guide ts=some z := by
  induction ts with
  | nil => exact ⟨_,rfl⟩
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    obtain ⟨⟨us,c⟩,C⟩ := ih (fun t T => G t (List.mem_cons_of_mem _ T))
    by_cases A : a=0
    · exact ⟨(us,c),by simp [cancelling,C,A]⟩
    · obtain ⟨l,u,b,Z,R⟩ := G (j,a) (by simp) A
      exact ⟨(((if 0<a then l else u),a.natAbs)::us,(a.natAbs:ℤ)*b+c),by simp [cancelling,C,A,Z,R]⟩

theorem propose_exact (rs : List Row) (guide : Guide) (row j : ℕ) (r : Row)
    (R : rs[row]?=some r)
    (a : ℤ) (A : a = dot (basis j) (compactTerms r.terms)) (NZ : a≠0)
    (uses : List Use) (b : ℤ)
    (C : cancelling rs guide (keepOut j (compactTerms r.terms))=some (uses,b)) :
    ∃ h, propose rs guide row j=some h ∧ h.uses=(row,1)::uses ∧
      h.divisor=a.natAbs ∧ h.newRow.rhs=(r.rhs+b)/(a.natAbs:ℤ) ∧
      compactTerms h.newRow.terms=[(j,unitSign a)] := by
  obtain ⟨s,S,B,D⟩ := cancelling_spec _ _ _ _ _ C
  let c := plusScaled 1 r s
  have V (v : ℕ → ℤ) : dot v c.terms=a*v j := by
    simp only [c,plusScaled,dot_append,dot_scale,Int.natCast_one,one_mul,D]
    have L := dot_split v j (compactTerms r.terms)
    rw [dot_compact,← A] at L
    omega
  obtain ⟨q,Q,F,J⟩ := round_mono_exact c j a NZ V
  refine ⟨⟨(row,1)::uses,a.natAbs,q⟩,?_,rfl,rfl,?_,J⟩
  · have F : combine rs ((row,1)::uses)=some c := by simp [combine,R,S,c]
    simp [propose,R,C,← A,F,Q]
  · simpa [c,plusScaled,B] using F

#print axioms closes_of
#print axioms round_mono_exact
#print axioms propose_exact
end BurningVerified.Symbolic.Refute
