import SliceWire
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.Refute.Transport

inductive Shape
  | leaf
  | unary (s : Shape)
  | binary (a b : Shape)

def proofShape : Proof→Shape
  | .close _ | .point _ _ => .leaf
  | .cut _ _ p => .unary (proofShape p)
  | .split _ _ l r => .binary (proofShape l) (proofShape r)

def Shape.stack : ℕ→Shape→Shape
  | 0,s => s
  | m+1,s => .unary (stack m s)

def Shape.nodes : Shape→ℕ
  | .leaf => 1
  | .unary s => 1+s.nodes
  | .binary l r => 1+l.nodes+r.nodes

def Shape.leaves : Shape→ℕ
  | .leaf => 1
  | .unary s => s.leaves
  | .binary l r => l.leaves+r.leaves

def Shape.height : Shape→ℕ
  | .leaf => 1
  | .unary s => 1+s.height
  | .binary l r => 1+max l.height r.height

theorem prefix_nodes (m : ℕ) (s : Shape) : (s.stack m).nodes=s.nodes+m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1+(s.stack m).nodes=s.nodes+(m+1)
    rw [ih]
    omega

theorem prefix_leaves (m : ℕ) (s : Shape) : (s.stack m).leaves=s.leaves := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem prefix_height (m : ℕ) (s : Shape) : (s.stack m).height=s.height+m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1+(s.stack m).height=s.height+(m+1)
    rw [ih]
    omega

theorem height_proofShape (p : Proof) : (proofShape p).height=proofDepth p := by
  induction p <;> simp_all [proofShape,Shape.height,proofDepth]

theorem normalize_shape (rs : List Row) (p q : Proof) (E : normalizePoints rs p=some q) :
    proofShape q=proofShape p := by
  induction p generalizing rs q with
  | close us =>
    cases E
    rfl
  | point bad pins =>
    cases K : closePoint rs bad pins with
    | none => simp [normalizePoints,K] at E
    | some us =>
      have J : Proof.close us=q := by simpa [normalizePoints,K] using E
      subst q
      rfl
  | cut us k p ih =>
    cases K : (combine rs us).bind (roundRow k) with
    | none => simp [normalizePoints,K] at E
    | some row =>
      cases R : normalizePoints (row::rs) p with
      | none => simp [normalizePoints,K,R] at E
      | some r =>
        have J : Proof.cut us k r=q := by simpa [normalizePoints,K,R] using E
        subst q
        simp only [proofShape,ih _ _ R]
  | split ts b l r ihl ihr =>
    cases K : normalizePoints (low ts b::rs) l with
    | none => simp [normalizePoints,K] at E
    | some p =>
      cases R : normalizePoints (high ts b::rs) r with
      | none => simp [normalizePoints,K,R] at E
      | some p' =>
        have J : Proof.split ts b p p'=q := by simpa [normalizePoints,K,R] using E
        subst q
        simp only [proofShape,ihl _ _ K,ihr _ _ R]

theorem lift_shape (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (f : ℕ→ℕ)
    (p q : Proof) (E : liftProof C o f p=some q) : proofShape q=proofShape p := by
  induction p generalizing f q with
  | close us =>
    cases E
    rfl
  | point bad pins => contradiction
  | cut us k p ih =>
    cases R : liftProof C o (bump f) p with
    | none => simp [liftProof,R] at E
    | some r =>
      have J : Proof.cut (relabel f us) k r=q := by simpa [liftProof,R] using E
      subst q
      simp only [proofShape,ih _ _ R]
  | split ts b l r ihl ihr =>
    cases K : liftProof C o (bump f) l with
    | none => simp [liftProof,K] at E
    | some p =>
      cases R : liftProof C o (bump f) r with
      | none => simp [liftProof,K,R] at E
      | some p' =>
        have J : Proof.split (liftTerms C ts) (b+dot o (liftTerms C ts)) p p'=q :=
          by simpa [liftProof,K,R] using E
        subst q
        simp only [proofShape,ihl _ _ K,ihr _ _ R]

theorem transport_shape (C : ℕ→List (Term ℕ)) (o : ℕ→ℤ) (src : List Row) (f : ℕ→ℕ)
    (p q : Proof) (E : transportProof C o src f p=some q) :
    proofShape q=proofShape p := by
  unfold transportProof at E
  cases K : normalizePoints src p with
  | none => simp [K] at E
  | some u =>
    have L : liftProof C o f u=some q := by simpa [K] using E
    exact (lift_shape C o f u q L).trans (normalize_shape src p u K)

theorem prepare_ops_count {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (rs : List (Row×ℕ)) (P : Prepared) (E : prepare a k i j base rs=some P) :
    P.ops.length=rs.length := by
  induction rs generalizing P with
  | nil =>
    cases E
    rfl
  | cons p rs ih =>
    obtain ⟨r,idx⟩ := p
    cases R : prepare a k i j base rs with
    | none => simp [prepare,R] at E
    | some Q =>
      let u := cancelUses (Lattice.headCoeff a (coeffOf (n+1) r.terms)) (Q.extra.length+i)
          (Q.extra.length+j) (Q.extra.length+idx)
      cases K : (combine (Q.extra++base) u).bind (roundRow 1) with
      | none => dsimp [u] at K; simp [prepare,R,K] at E
      | some row =>
        dsimp [u] at K
        have T : (⟨row::Q.extra,Q.ops++[u]⟩ : Prepared)=P := by
          simpa [prepare,R,K,u] using E
        subst P
        simp [ih Q R]

theorem wrap_shape (ops : List (List Use)) (q : Proof) :
    proofShape (wrap ops q)=(proofShape q).stack ops.length := by
  induction ops with
  | nil => rfl
  | cons u us ih =>
    change (proofShape (wrap us q)).unary=(proofShape q).stack (us.length+1)
    rw [ih]
    rfl

theorem compileSlice_shape {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (p q : Proof) (E : compileSlice a k i j base p=some q) :
    proofShape q=(proofShape p).stack base.length := by
  unfold compileSlice at E
  cases R : prepare a k i j base base.zipIdx with
  | none => simp [R] at E
  | some P =>
    cases T : transportProof (chart a) (fun _=>0) (childSystem a k base).rows id p with
    | none => simp [R,T] at E
    | some z =>
      have K : wrap P.ops z=q := by simpa [R,T] using E
      rw [← K,wrap_shape,transport_shape _ _ _ _ p z T,prepare_ops_count _ _ _ _ _ _ _ R,
        List.length_zipIdx]

theorem liftWire_shape (A : Numbered) (R : SliceRequest) (p q : Proof)
    (E : liftWire A R p=some q) : proofShape q=(proofShape p).stack A.rows.length := by
  unfold liftWire at E
  split at E
  · unfold compileGuarded at E
    split at E
    · exact compileSlice_shape _ _ _ _ _ _ _ E
    · contradiction
  · contradiction

theorem liftWire_exact_counts (A : Numbered) (R : SliceRequest) (p q : Proof)
    (E : liftWire A R p=some q) :
    (proofShape q).nodes=(proofShape p).nodes+A.rows.length ∧
      (proofShape q).leaves=(proofShape p).leaves ∧ proofDepth q=proofDepth p+A.rows.length := by
  have K := liftWire_shape A R p q E
  rw [←height_proofShape q,←height_proofShape p,K,prefix_nodes,prefix_leaves,prefix_height]
  simp

#print axioms liftWire_exact_counts
end BurningVerified.Symbolic.Refute.Transport
