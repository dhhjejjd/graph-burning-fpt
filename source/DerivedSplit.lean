import OneSplit
set_option maxHeartbeats 1800000

namespace BurningVerified.Symbolic.Refute.Transport

theorem combine_prepend (r : Row) (rs : List Row) (us : List Use) :
    combine (r::rs) (relabel (·+1) us)=combine rs us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨i,k⟩ := u
    rw [show relabel (·+1) ((i,k)::us)=(i+1,k)::relabel (·+1) us from rfl]
    simp only [combine,List.getElem?_cons_succ,ih]

theorem combine_scope (w : ℕ) (rs : List Row) (W : wellScoped w rs)
    (us : List Use) (q : Row) (Q : combine rs us=some q) :
    ∀ t∈q.terms,t.1<w := by
  induction us generalizing q with
  | nil =>
    cases Q
    simp
  | cons u us ih =>
    obtain ⟨i,k⟩ := u
    cases E : rs[i]? with
    | none => simp [combine,E] at Q
    | some r =>
      cases P : combine rs us with
      | none => simp [combine,E,P] at Q
      | some s =>
        have H : plusScaled k r s=q := by simpa [combine,E,P] using Q
        subst q
        intro t T
        rcases List.mem_append.mp T with T|T
        · obtain ⟨v,V,rfl⟩ := List.mem_map.mp T
          exact W r (List.mem_of_getElem? E) v V
        · exact ih _ P t T

theorem scale_scoped {w : ℕ} (a : ℤ) (ts : List (Term ℕ)) (S : ∀ t∈ts,t.1<w) :
    ∀ t∈scale a ts,t.1<w := by
  intro t T
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
  exact S u U

def derivedSplit (ts : List (Term ℕ)) (num : ℤ) (den : ℕ)
    (pos neg : List Use) : Proof :=
  .split ts (num/(den:ℤ))
    (.close ((0,den)::relabel (·+1) neg))
    (.close ((0,den)::relabel (·+1) pos))

/-- An affine value can be learned from either dual row, not just from
    explicit opposite rows in the input. The emitted proof has three nodes
    and contains the supplied row-combination multipliers. -/
theorem derivedSplit_checked (A : Numbered) (ts : List (Term ℕ)) (num : ℤ) (den : ℕ)
    (pos neg : List Use) (r s : Row)
    (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (D : 0<den) (N : num%(den:ℤ)≠0)
    (R : combine A.rows pos=some r) (S' : combine A.rows neg=some s)
    (P : Equivalent r ⟨scale den ts,num⟩)
    (Q : Equivalent s ⟨scale (-(den:ℤ)) ts,-num⟩) :
    checkNumbered A (derivedSplit ts num den pos neg)=true := by
  let b := num/(den:ℤ)
  have L : combine (low ts b::A.rows) ((0,den)::relabel (·+1) neg)=
      some (plusScaled den (low ts b) s) := by
    simp [combine,combine_prepend,S']
  have H : combine (high ts b::A.rows) ((0,den)::relabel (·+1) pos)=
      some (plusScaled den (high ts b) r) := by
    simp [combine,combine_prepend,R]
  have D' : (0:ℤ)<den := by exact_mod_cast D
  have M := Int.emod_add_mul_ediv num den
  have M0 := Int.emod_nonneg num D'.ne'
  have M1 := Int.emod_lt_of_pos num D'
  have L0 : (den:ℤ)*b-num<0 := by dsimp [b]; omega
  have H0 : (den:ℤ)*(b+1)>num := by rw [mul_add,mul_one]; dsimp [b]; omega
  have LC : closes (plusScaled den (low ts b) s)=true := by
    apply Fourier.closes_of_constant
    · intro v
      simp only [plusScaled,low,dot_append,dot_scale,Q.2 v]
      ring
    · have E : s.rhs= -num := Q.1
      simpa [plusScaled,low,E,sub_eq_add_neg] using L0
  have HC : closes (plusScaled den (high ts b) r)=true := by
    apply Fourier.closes_of_constant
    · intro v
      simp only [plusScaled,high,dot_append,dot_scale,P.2 v]
      ring
    · have E : r.rhs=num := P.1
      change (den:ℤ)*(-(b+1))+r.rhs<0
      rw [E,mul_neg]
      omega
  have G := (scoped_exact _ _).mpr W
  have G' : ts.all (fun t=>decide (t.1<A.width))=true :=
    List.all_eq_true.mpr (fun t T=>decide_eq_true (S t T))
  change (scopeCheck A.width A.rows && checkTree A.width A.rows (derivedSplit ts num den pos neg))=true
  rw [G,derivedSplit,checkTree,G']
  change (true && (true && checkTree A.width (low ts b::A.rows) (.close ((0,den)::relabel (·+1) neg))) &&
    checkTree A.width (high ts b::A.rows) (.close ((0,den)::relabel (·+1) pos)))=true
  simp [checkTree,L,H,LC,HC]

def deriveOneSplit (A : Numbered) (ts : List (Term ℕ)) (num : ℤ) (den : ℕ)
    (pos neg : List Use) : Option Proof := do
  let p ← combine A.rows pos
  let q ← combine A.rows neg
  if scopeCheck A.width A.rows && ts.all (fun t=>decide (t.1<A.width)) &&
     decide (0<den ∧ num%(den:ℤ)≠0) &&
     equivalentAtWidth A.width p ⟨scale den ts,num⟩ &&
     equivalentAtWidth A.width q ⟨scale (-(den:ℤ)) ts,-num⟩ then
    pure (derivedSplit ts num den pos neg)
  else none

theorem deriveOneSplit_sound (A : Numbered) (ts : List (Term ℕ)) (num : ℤ) (den : ℕ)
    (pos neg : List Use) (r : Proof) (H : deriveOneSplit A ts num den pos neg=some r) :
    checkNumbered A r=true := by
  unfold deriveOneSplit at H
  cases P : combine A.rows pos with
  | none => simp [P] at H
  | some p =>
    cases Q : combine A.rows neg with
    | none => simp [P,Q] at H
    | some q =>
      simp only [P,Q,Bind.bind,Option.bind] at H
      split at H
      · rename_i G
        change some (derivedSplit ts num den pos neg)=some r at H
        cases H
        simp only [Bool.and_eq_true,decide_eq_true_eq] at G
        have W := (scoped_exact _ _).mp G.1.1.1.1
        have S : ∀ t∈ts,t.1<A.width := fun t T=>
          of_decide_eq_true (List.all_eq_true.mp G.1.1.1.2 t T)
        obtain ⟨D,N⟩ := G.1.1.2
        have X := equivalentAtWidth_sound A.width p ⟨scale den ts,num⟩
          (combine_scope _ _ W _ _ P) (scale_scoped _ _ S) G.1.2
        have Y := equivalentAtWidth_sound A.width q ⟨scale (-(den:ℤ)) ts,-num⟩
          (combine_scope _ _ W _ _ Q) (scale_scoped _ _ S) G.2
        exact derivedSplit_checked A ts num den pos neg p q W S D N P Q X Y
      · contradiction

#print axioms deriveOneSplit_sound
end BurningVerified.Symbolic.Refute.Transport
