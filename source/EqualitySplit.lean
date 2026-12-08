import FourierClose
set_option maxHeartbeats 1300000

namespace BurningVerified.Symbolic.Refute.Fourier

def exactEquationProof (ts : List (Term ℕ)) (b : ℤ) (d i j : ℕ) : Proof :=
  .split (divTerms d ts) (b/d)
    (.close [(0,d),(j+1,1)]) (.close [(0,d),(i+1,1)])

private theorem pairCombine (rs : List Row) (z : Row) (i d : ℕ) (r : Row)
    (E : rs[i]?=some r) :
    combine (z::rs) [(0,d),(i+1,1)]=some (plusScaled d z (plusScaled 1 r ⟨[],0⟩)) := by
  simp [combine,E]

private theorem split_scoped (ts : List (Term ℕ)) (w d : ℕ)
    (V : ∀ t∈ts,t.1<w) : (divTerms d ts).all (fun t => decide (t.1<w))=true := by
  apply List.all_eq_true.mpr
  intro t T
  obtain ⟨r,R,rfl⟩ := List.mem_map.mp T
  exact decide_eq_true (V r R)

/-- For an equality with integer coefficients divisible by d but an
    incompatible right side, a single general split and two original-row
    combinations suffice. The certificate is independent of box size. -/
theorem exactEquationProof_checked (A : Numbered) (ts : List (Term ℕ))
    (b : ℤ) (d i j : ℕ) (W : wellScoped A.width A.rows)
    (I : A.rows[i]?=some ⟨ts,b⟩)
    (J : A.rows[j]?=some ⟨scale (-1) ts,-b⟩)
    (D : 0<d) (T : ∀ t∈ts,t.2%(d:ℤ)=0) (B : b%(d:ℤ)≠0) :
    checkNumbered A (exactEquationProof ts b d i j)=true := by
  let xs := divTerms (d:ℤ) ts
  let q := b/(d:ℤ)
  let l := low xs q
  let h := high xs q
  have L : combine (l::A.rows) [(0,d),(j+1,1)] =
      some (plusScaled d l (plusScaled 1 ⟨scale (-1) ts,-b⟩ ⟨[],0⟩)) :=
    pairCombine _ _ _ _ _ J
  have H : combine (h::A.rows) [(0,d),(i+1,1)] =
      some (plusScaled d h (plusScaled 1 ⟨ts,b⟩ ⟨[],0⟩)) :=
    pairCombine _ _ _ _ _ I
  have dpos : (0:ℤ)<d := by exact_mod_cast D
  have M := Int.emod_add_mul_ediv b d
  have M0 := Int.emod_nonneg b dpos.ne'
  have M1 := Int.emod_lt_of_pos b dpos
  have Q0 : (d:ℤ)*q-b<0 := by dsimp [q]; omega
  have Q1 : -(d:ℤ)*(q+1)+b<0 := by rw [mul_add]; dsimp [q]; rw [neg_mul,mul_one]; omega
  have Z (v : ℕ→ℤ) : dot v xs*(d:ℤ)=dot v ts := dot_divTerms _ _ _ T
  have C0 : closes (plusScaled d l (plusScaled 1 ⟨scale (-1) ts,-b⟩ ⟨[],0⟩))=true := by
    apply closes_of_constant
    · intro v
      simp only [plusScaled,l,low,dot_append,dot_scale]
      have U : dot v ([] : List (Term ℕ))=0 := rfl
      rw [U,← Z v]; ring
    · simpa [plusScaled,l,low,sub_eq_add_neg] using Q0
  have C1 : closes (plusScaled d h (plusScaled 1 ⟨ts,b⟩ ⟨[],0⟩))=true := by
    apply closes_of_constant
    · intro v
      simp only [plusScaled,h,high,dot_append,dot_scale]
      have U : dot v ([] : List (Term ℕ))=0 := rfl
      rw [U,← Z v]; ring
    · change ((d:ℤ)*(-(q+1))+(1*b+0))<0
      convert Q1 using 1; ring
  have S0 : A.rows.all (fun r => r.terms.all (fun t => decide (t.1<A.width)))=true :=
    List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
      (fun t V => decide_eq_true (W r R t V)))
  have S1 := split_scoped ts A.width d (fun t R => W _ (List.mem_of_getElem? I) t R)
  rw [checkNumbered,S0,exactEquationProof,checkTree,S1]
  change (true && (true && checkTree A.width (l::A.rows) (.close [(0,d),(j+1,1)]) &&
        checkTree A.width (h::A.rows) (.close [(0,d),(i+1,1)]))) = true
  simp [checkTree,L,H,C0,C1]

#print axioms exactEquationProof_checked
end BurningVerified.Symbolic.Refute.Fourier
