import SparseSlice
set_option maxHeartbeats 2000000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def negRow (r : Row) : Row := ⟨scale (-1) r.terms,-r.rhs⟩

def EquationAt {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (rows : List Row) : Prop :=
  ∃ p q,rows[i]?=some p ∧ rows[j]?=some q ∧
    Equivalent p (denseRow a k) ∧ Equivalent q (negRow (denseRow a k))

theorem dotZero (ts : List (Term ℕ)) : dot (fun _=>0) ts=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.2*0+dot (fun _=>0) ts=0
    simp [ih]

def cancelUses (α : ℤ) (i j index : ℕ) : List Use :=
  [if 0≤α then (j,α.toNat) else (i,(-α).toNat),(index,1)]

theorem combine_two (rs : List Row) (i j d : ℕ) (a b : Row)
    (I : rs[i]?=some a) (J : rs[j]?=some b) :
    combine rs [(i,d),(j,1)]=some (plusScaled d a (plusScaled 1 b ⟨[],0⟩)) := by
  simp [combine,I,J]

theorem cancel_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (A : divisor a=1)
    (i j idx : ℕ) (rows : List Row) (M : EquationAt a k i j rows) (r : Row)
    (R : rows[idx]?=some r) (S : ∀ t∈r.terms,t.1<n+1) :
    ∃ q, (combine rows (cancelUses (headCoeff a (coeffOf (n+1) r.terms)) i j idx)).bind
        (roundRow 1)=some q ∧ Equivalent q (lift (chart a) (fun _=>0) (childRow a k r)) := by
  obtain ⟨p,q,I,J,P,Q⟩ := M
  let α := headCoeff a (coeffOf (n+1) r.terms)
  let target := lift (chart a) (fun _=>0) (childRow a k r)
  have T : target.rhs=r.rhs-α*k := by
    simp only [target,lift,dotZero,add_zero,childRow,denseRow,α]
  have subDot (v : ℕ→ℤ) : dot v r.terms=
        α*dot v (denseTerms a)+dot v target.terms := primitive_decomposition a k r A S v
  have U (v : ℕ→ℤ) : dot v p.terms=dot v (denseTerms a) := P.2 v
  have V (v : ℕ→ℤ) : dot v q.terms= -(dot v (denseTerms a)) := by
    rw [Q.2 v]
    simp [negRow,denseRow,dot_scale]
  have U' : p.rhs=k := P.1
  have V' : q.rhs= -k := Q.1
  let yes := plusScaled α.toNat q (plusScaled 1 r ⟨[],0⟩)
  let no := plusScaled (-α).toNat p (plusScaled 1 r ⟨[],0⟩)
  have y (H : 0≤α) : Equivalent yes target := by
    refine ⟨?_,fun v=>?_⟩
    · simp [yes,plusScaled,V',T,Int.toNat_of_nonneg H]
      ring
    · simp only [yes,plusScaled,dot_append,dot_scale,Int.toNat_of_nonneg H,V v]
      have Z : dot v ([] : List (Term ℕ))=0 := rfl
      rw [Z,subDot v]
      ring
  have z (H : α<0) : Equivalent no target := by
    have N : 0≤ -α := by omega
    refine ⟨?_,fun v=>?_⟩
    · simp [no,plusScaled,U',T,Int.toNat_of_nonneg N]
      ring
    · simp only [no,plusScaled,dot_append,dot_scale,Int.toNat_of_nonneg N,U v]
      have Z : dot v ([] : List (Term ℕ))=0 := rfl
      rw [Z,subDot v]
      ring
  have mkRound (raw : Row) (W : Equivalent raw target) :
      ∃ e,roundRow 1 raw=some e ∧ Equivalent e target := by
    apply round_from_multiple 1 raw target (by decide)
    · simpa using W.1.symm
    · intro v
      simpa using (W.2 v).symm
  by_cases E : 0≤α
  · obtain ⟨u,F,G⟩ := mkRound yes (y E)
    refine ⟨u,?_,G⟩
    change (combine rows (cancelUses α i j idx)).bind (roundRow 1)=some u
    simp only [cancelUses,if_pos E]
    rw [combine_two rows j idx α.toNat q r J R]
    exact F
  · obtain ⟨u,F,G⟩ := mkRound no (z (by omega))
    refine ⟨u,?_,G⟩
    change (combine rows (cancelUses α i j idx)).bind (roundRow 1)=some u
    simp only [cancelUses,if_neg E]
    rw [combine_two rows i idx (-α).toNat p r I R]
    exact F

structure Prepared where
  extra : List Row
  ops : List (List Use)

def wrap (ops : List (List Use)) (q : Proof) : Proof :=
  ops.foldr (fun u p=> .cut u 1 p) q

theorem wrap_last (ops : List (List Use)) (u : List Use) (q : Proof) :
    wrap (ops++[u]) q=wrap ops (.cut u 1 q) := by simp [wrap,List.foldr_append]

def prepare {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row) :
    List (Row × ℕ) → Option Prepared
  | [] => some ⟨[],[]⟩
  | (r,idx)::rs => do
    let P ← prepare a k i j base rs
    let s := P.extra.length
    let us := cancelUses (headCoeff a (coeffOf (n+1) r.terms)) (s+i) (s+j) (s+idx)
    let q ← (combine (P.extra++base) us).bind (roundRow 1)
    pure ⟨q::P.extra,P.ops++[us]⟩

theorem shift_get (extra base : List Row) (i : ℕ) :
    (extra++base)[extra.length+i]?=base[i]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem prepare_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (A : divisor a=1) (M : EquationAt a k i j base) (S : wellScoped (n+1) base)
    (src : List (Row × ℕ)) (T : ∀ x∈src,base[x.2]?=some x.1) :
    ∃ P,prepare a k i j base src=some P ∧
      Matching (chart a) (fun _=>0) id (src.map (fun x=>childRow a k x.1)) (P.extra++base) ∧
      (∀ p,checkTree (n+1) (P.extra++base) p=true → checkTree (n+1) base (wrap P.ops p)=true) ∧
      P.extra.length=src.length := by
  induction src with
  | nil => exact ⟨⟨[],[]⟩,rfl,fun _ _ E=>by simp at E,fun _ H=>H,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,idx⟩ := x
    obtain ⟨P,E,Q,H,L⟩ := ih (fun x X=>T x (List.mem_cons_of_mem _ X))
    let s := P.extra.length
    have W : EquationAt a k (s+i) (s+j) (P.extra++base) := by
      obtain ⟨u,v,U,V,Y,Z⟩ := M
      exact ⟨u,v,(shift_get P.extra base i).trans U,(shift_get P.extra base j).trans V,Y,Z⟩
    have R : base[idx]?=some r := T (r,idx) (by simp)
    obtain ⟨q,F,G⟩ := cancel_checked a k A (s+i) (s+j) (s+idx) (P.extra++base) W r
      ((shift_get P.extra base idx).trans R) (S r (List.mem_of_getElem? R))
    let uses := cancelUses (headCoeff a (coeffOf (n+1) r.terms)) (s+i) (s+j) (s+idx)
    refine ⟨⟨q::P.extra,P.ops++[uses]⟩,?_,?_,?_,by simp [L]⟩
    · simp only [prepare,E,uses,s]
      change Option.bind ((combine (P.extra++base) uses).bind (roundRow 1)) _=_
      rw [F]; rfl
    · have B : bump id = id := funext fun i => by cases i <;> rfl
      have V := matching_cons Q G
      rwa [B] at V
    · intro p K
      rw [wrap_last]
      apply H
      simp only [checkTree]
      rw [F]
      exact K

#print axioms prepare_checked
end BurningVerified.Symbolic.Refute.Transport
