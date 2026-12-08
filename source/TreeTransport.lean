import AffineRound
set_option maxHeartbeats 1600000

namespace BurningVerified.Symbolic.Refute.Transport

def relabel (f : ℕ→ℕ) (us : List Use) : List Use :=
  us.map fun (i,k)=> (f i,k)

def bump (f : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | i+1 => f i+1

def Matching (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (f : ℕ→ℕ)
    (src dst : List Row) : Prop :=
  ∀ i a,src[i]?=some a → ∃ b,dst[f i]?=some b ∧ Equivalent b (lift C o a)

theorem matching_cons {C : ℕ→List (Term ℕ)} {o : ℕ→ℤ} {f : ℕ→ℕ}
    {src dst : List Row} {a b : Row} (M : Matching C o f src dst)
    (E : Equivalent b (lift C o a)) :
    Matching C o (bump f) (a::src) (b::dst) := by
  intro i p P
  cases i with
  | zero =>
    have J : a=p := Option.some.inj P
    exact ⟨b,rfl,J ▸ E⟩
  | succ i =>
    obtain ⟨z,Z,T⟩ := M i p P
    exact ⟨z,Z,T⟩

theorem eq_plus {k : ℕ} {a b c d : Row} (A : Equivalent a c) (B : Equivalent b d) :
    Equivalent (plusScaled k a b) (plusScaled k c d) := by
  refine ⟨?_,fun v=>?_⟩
  · simp only [plusScaled,A.1,B.1]
  · simp only [plusScaled,dot_append,dot_scale,A.2 v,B.2 v]

theorem combine_lift {C : ℕ→List (Term ℕ)} {o : ℕ→ℤ} {f : ℕ→ℕ}
    {src dst : List Row} (M : Matching C o f src dst) (us : List Use) (a : Row)
    (P : combine src us=some a) :
    ∃ b,combine dst (relabel f us)=some b ∧ Equivalent b (lift C o a) := by
  induction us generalizing a with
  | nil =>
    cases P
    exact ⟨⟨[],0⟩,rfl,⟨rfl,fun _=>rfl⟩⟩
  | cons pair us ih =>
    obtain ⟨i,k⟩ := pair
    cases I : src[i]? with
    | none => simp [combine,I] at P
    | some r =>
      cases J : combine src us with
      | none => simp [combine,I,J] at P
      | some s =>
        have L : plusScaled k r s=a := by simpa [combine,I,J] using P
        subst a
        obtain ⟨b,B,E⟩ := M i r I
        obtain ⟨c,F,G⟩ := ih s J
        refine ⟨plusScaled k b c,?_,?_⟩
        · change combine dst ((f i,k)::relabel f us)=_
          simp [combine,B,F]
        · rw [lift_plusScaled]
          exact eq_plus E G

theorem lifted_closes (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (a b : Row)
    (A : closes a=true) (E : Equivalent b (lift C o a)) :
    closes b=true := by
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at A
  have Z (v : ℕ→ℤ) : dot v a.terms=0 := by
    rw [← dot_normalize]
    exact dot_zero_coeff v _ A.2
  apply Fourier.closes_of_constant b
  · intro v
    rw [E.2 v]
    exact (liftTerms_dot C a.terms v).trans (Z _)
  · rw [E.1]
    change a.rhs+dot o (liftTerms C a.terms)<0
    rw [liftTerms_dot,Z,add_zero]
    exact A.1

def liftProof (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (f : ℕ→ℕ) : Proof→Option Proof
  | .close us => some (.close (relabel f us))
  | .point _ _ => none
  | .cut us k p => (liftProof C o (bump f) p).map (Proof.cut (relabel f us) k)
  | .split ts b l r => do
    let p ← liftProof C o (bump f) l
    let q ← liftProof C o (bump f) r
    pure (.split (liftTerms C ts) (b+dot o (liftTerms C ts)) p q)

theorem lift_scope (C : ℕ→List (Term ℕ)) (w v : ℕ)
    (S : ∀ j<w,∀ t∈C j,t.1<v) (ts : List (Term ℕ))
    (M : ts.all (fun t=>decide (t.1<w))=true) :
    (liftTerms C ts).all (fun t=>decide (t.1<v))=true := by
  apply List.all_eq_true.mpr
  intro t T
  obtain ⟨s,U,V⟩ := List.mem_flatMap.mp T
  obtain ⟨a,A,rfl⟩ := List.mem_map.mp V
  exact decide_eq_true (S s.1 (of_decide_eq_true (List.all_eq_true.mp M s U)) a A)

theorem liftProof_checked (w v : ℕ) (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ)
    (S : ∀ j<w,∀ t∈C j,t.1<v) (p : Proof) (F : p.pointFree=true)
    (src dst : List Row) (f : ℕ→ℕ) (M : Matching C o f src dst)
    (P : checkTree w src p=true) :
    ∃ q,liftProof C o f p=some q ∧ checkTree v dst q=true := by
  induction p generalizing src dst f with
  | close us =>
    cases E : combine src us with
    | none => simp [checkTree,E] at P
    | some a =>
      obtain ⟨b,B,T⟩ := combine_lift M us a E
      have A : closes a=true := by simpa [checkTree,E] using P
      exact ⟨.close (relabel f us),rfl,by simp [checkTree,B,lifted_closes C o a b A T]⟩
  | point bad pins => contradiction
  | cut us k p ih =>
    cases E : combine src us with
    | none => simp [checkTree,E] at P
    | some a =>
      cases R : roundRow k a with
      | none => simp [checkTree,E,R] at P
      | some c =>
        obtain ⟨b,B,J⟩ := combine_lift M us a E
        obtain ⟨d,D,H⟩ := lift_round C o k a c R
        obtain ⟨e,U,T⟩ := Equivalent.round_congr _ _ _ _ ⟨J.1.symm,fun v=> (J.2 v).symm⟩ D
        have N : Equivalent e (lift C o c) := ⟨T.1.trans H.1,fun v=>(T.2 v).trans (H.2 v)⟩
        obtain ⟨q,Q,K⟩ := ih F (c::src) (e::dst) (bump f) (matching_cons M N)
          (by simpa [checkTree,E,R] using P)
        exact ⟨.cut (relabel f us) k q,by simp [liftProof,Q],by simp [checkTree,B,U,K]⟩
  | split ts b l r ihl ihr =>
    simp only [Proof.pointFree,Bool.and_eq_true] at F
    simp only [checkTree,Bool.and_eq_true] at P
    let ls := liftTerms C ts
    let d := b+dot o ls
    have EL : Equivalent (low ls d) (lift C o (low ts b)) := by rw [lift_low]; exact ⟨rfl,fun _=>rfl⟩
    have EH : Equivalent (high ls d) (lift C o (high ts b)) := by rw [lift_high]; exact ⟨rfl,fun _=>rfl⟩
    obtain ⟨p',L,H⟩ := ihl F.1 _ _ _ (matching_cons M EL) P.1.2
    obtain ⟨q',R,K⟩ := ihr F.2 _ _ _ (matching_cons M EH) P.2
    refine ⟨.split ls d p' q',?_,?_⟩
    · simp [liftProof,L,R,ls,d]
    · simp only [checkTree,Bool.and_eq_true]
      exact ⟨⟨lift_scope C w v S ts P.1.1,H⟩,K⟩

def transportProof (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (src : List Row) (f : ℕ→ℕ)
    (p : Proof) : Option Proof := (normalizePoints src p).bind (liftProof C o f)

theorem transportProof_checked (w v : ℕ) (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ)
    (S : ∀ j<w,∀ t∈C j,t.1<v) (src dst : List Row) (f : ℕ→ℕ)
    (M : Matching C o f src dst) (p : Proof) (P : checkTree w src p=true) :
    ∃ q,transportProof C o src f p=some q ∧ checkTree v dst q=true := by
  obtain ⟨r,R,F,K⟩ := normalizePoints_checked w src p P
  obtain ⟨q,Q,T⟩ := liftProof_checked w v C o S r F src dst f M K
  exact ⟨q,by simp [transportProof,R,Q],T⟩

#print axioms transportProof_checked
end BurningVerified.Symbolic.Refute.Transport
