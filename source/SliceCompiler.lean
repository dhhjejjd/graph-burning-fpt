import SlicePrepare
open scoped BigOperators
set_option maxHeartbeats 2000000

namespace BurningVerified.Symbolic.Refute.Transport
open _root_.BurningVerified.Symbolic.Refute.Lattice

def scopeCheck (n : ℕ) (rows : List Row) : Bool :=
  rows.all (fun r=> r.terms.all (fun t=> decide (t.1<n)))

theorem scoped_exact (n : ℕ) (rows : List Row) :
    scopeCheck n rows=true ↔ wellScoped n rows := by
  simp [scopeCheck,wellScoped,List.all_eq_true]

def equivalentAtWidth (n : ℕ) (r s : Row) : Bool :=
  decide (r.rhs=s.rhs) &&
    (List.finRange n).all (fun i=>decide (coeffOf n r.terms i=coeffOf n s.terms i))

theorem equivalentAtWidth_sound (n : ℕ) (r s : Row)
    (R : ∀ t∈r.terms,t.1<n) (S : ∀ t∈s.terms,t.1<n)
    (P : equivalentAtWidth n r s=true) : Equivalent r s := by
  simp only [equivalentAtWidth,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_finRange,true_implies] at P
  refine ⟨P.1,fun v=>?_⟩
  rw [sparse_dot r.terms R,sparse_dot s.terms S,funext P.2]

def equationCheck {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row) : Bool :=
  match base[i]?,base[j]? with
  | some p,some q =>
    equivalentAtWidth (n+1) p (denseRow a k) &&
    equivalentAtWidth (n+1) q (negRow (denseRow a k))
  | _,_ => false

theorem equationCheck_sound {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (S : wellScoped (n+1) base)
    (H : equationCheck a k i j base=true) : EquationAt a k i j base := by
  unfold equationCheck at H
  split at H
  · rename_i p q P Q
    simp only [Bool.and_eq_true] at H
    refine ⟨p,q,P,Q,
      equivalentAtWidth_sound _ _ _ (S p (List.mem_of_getElem? P)) (dense_scope a) H.1,
      equivalentAtWidth_sound _ _ _ (S q (List.mem_of_getElem? Q)) ?_ H.2⟩
    intro t T
    obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
    exact dense_scope a u U
  · contradiction

def childSystem {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) : Numbered :=
  ⟨n,base.map (childRow a k)⟩

theorem childSystem_scoped {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row) :
    wellScoped n (childSystem a k base).rows := by
  intro r R
  obtain ⟨u,U,rfl⟩ := List.mem_map.mp R
  exact child_scope a k u

theorem zipIdx_original (base : List Row) (x : Row × ℕ) (X : x∈base.zipIdx) :
    base[x.2]?=some x.1 := by
  obtain ⟨r,i⟩ := x
  have H := List.mem_zipIdx X
  have L : i<base.length := by omega
  simpa [List.getElem?_eq_getElem L] using H.2.2.symm

def compileSlice {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (p : Proof) : Option Proof := do
  let P ← prepare a k i j base base.zipIdx
  let q ← transportProof (chart a) (fun _=>0) (childSystem a k base).rows id p
  pure (wrap P.ops q)

theorem compileSlice_checked {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (A : divisor a=1) (M : EquationAt a k i j base)
    (S : wellScoped (n+1) base) (p : Proof) (P : checkNumbered (childSystem a k base) p=true) :
    ∃ q,compileSlice a k i j base p=some q ∧ checkNumbered ⟨n+1,base⟩ q=true := by
  obtain ⟨z,Z,L,T,E⟩ := prepare_checked a k i j base A M S base.zipIdx (zipIdx_original base)
  have Zip : (base.zipIdx.map fun x=>childRow a k x.1)=(childSystem a k base).rows := by
    change (base.zipIdx.map (childRow a k ∘ Prod.fst))=base.map (childRow a k)
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [Zip] at L
  simp only [checkNumbered,Bool.and_eq_true] at P
  obtain ⟨q,Q,H⟩ := transportProof_checked n (n+1) (chart a) (fun _=>0)
    (chart_scope a) _ _ id L p P.2
  refine ⟨wrap z.ops q,by simp [compileSlice,Z,Q],?_⟩
  simp only [checkNumbered,Bool.and_eq_true]
  exact ⟨(scoped_exact _ _).mpr S,T _ H⟩

def guard {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row) : Bool :=
  decide (divisor a=1) && scopeCheck (n+1) base && equationCheck a k i j base

def compileGuarded {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (p : Proof) : Option Proof :=
  if guard a k i j base && checkNumbered (childSystem a k base) p then
    compileSlice a k i j base p
  else none

theorem compileGuarded_success {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (p : Proof) (G : guard a k i j base=true)
    (P : checkNumbered (childSystem a k base) p=true) :
    ∃ q,compileGuarded a k i j base p=some q ∧ checkNumbered ⟨n+1,base⟩ q=true := by
  have H := G
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,scoped_exact] at H
  obtain ⟨q,Q,T⟩ := compileSlice_checked a k i j base H.1.1
    (equationCheck_sound a k i j base H.1.2 H.2) H.1.2 p P
  exact ⟨q,by simp [compileGuarded,G,P,Q],T⟩

theorem compileGuarded_sound {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (base : List Row) (p q : Proof) (H : compileGuarded a k i j base p=some q) :
    checkNumbered ⟨n+1,base⟩ q=true := by
  unfold compileGuarded at H
  split at H
  · rename_i E
    simp only [Bool.and_eq_true] at E
    obtain ⟨r,R,V⟩ := compileGuarded_success a k i j base p E.1 E.2
    unfold compileGuarded at R
    simp only [E.1,E.2,Bool.and_self,if_true] at R
    have J : r=q := Option.some.inj (R.symm.trans H)
    exact J ▸ V
  · contradiction

#print axioms compileSlice_checked
#print axioms compileGuarded_success
#print axioms compileGuarded_sound
end BurningVerified.Symbolic.Refute.Transport
