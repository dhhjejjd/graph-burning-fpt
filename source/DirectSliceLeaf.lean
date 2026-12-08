import PureRecertify
set_option maxHeartbeats 3400000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier _root_.BurningVerified.Symbolic.Refute.Lattice

/-- Ambient row equals a lifted child row plus an integer multiple of
    the slice equality. The signed coefficient is tracked explicitly. -/
def SliceRowRel {n : ℕ} (a : Fin (n+1)→ℤ) (k h : ℤ) (src dst : Row) : Prop :=
  dst.rhs=src.rhs+h*k ∧ ∀ v : ℕ→ℤ,
    dot v dst.terms=h*dot v (denseTerms a)+dot v (liftTerms (chart a) src.terms)

def HeadMatching {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (hs : List ℤ) (src dst : List Row) : Prop :=
  ∀ (i : ℕ) (r : Row),src[i]?=some r → ∃ t h,dst[i]?=some t ∧ hs[i]?=some h ∧ SliceRowRel a k h r t

def headRows {n : ℕ} (a : Fin (n+1)→ℤ) (base : List Row) : List ℤ :=
  base.map (fun r=>headCoeff a (coeffOf (n+1) r.terms))

theorem head_initial {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (base : List Row)
    (A : divisor a=1) (S : wellScoped (n+1) base) :
    HeadMatching a k (headRows a base) (childSystem a k base).rows base := by
  intro i r H
  change (base.map (childRow a k))[i]?=some r at H
  rw [List.getElem?_map] at H
  obtain ⟨t,T,rfl⟩ := Option.map_eq_some_iff.mp H
  let h := headCoeff a (coeffOf (n+1) t.terms)
  have E : (headRows a base)[i]?=some h := by simp [headRows,List.getElem?_map,T,h]
  refine ⟨t,h,T,E,?_,?_⟩
  · change t.rhs=t.rhs-h*k+h*k
    ring
  · intro v
    exact primitive_decomposition a k t A (S t (List.mem_of_getElem? T)) v

theorem head_cons {n : ℕ} {a : Fin (n+1)→ℤ} {k h : ℤ}
    {hs : List ℤ} {src dst : List Row} {r t : Row}
    (M : HeadMatching a k hs src dst) (R : SliceRowRel a k h r t) :
    HeadMatching a k (h::hs) (r::src) (t::dst) := by
  intro i u U
  cases i with
  | zero =>
    have J : r=u := Option.some.inj U
    exact ⟨t,h,rfl,rfl,J ▸ R⟩
  | succ i => exact M i u U

theorem head_low {n : ℕ} (a : Fin (n+1)→ℤ) (k j : ℤ) (ts : List (Term ℕ)) :
    SliceRowRel a k 0 (low ts j) (low (liftTerms (chart a) ts) j) := by
  simp [SliceRowRel,low]

theorem head_high {n : ℕ} (a : Fin (n+1)→ℤ) (k j : ℤ) (ts : List (Term ℕ)) :
    SliceRowRel a k 0 (high ts j) (high (liftTerms (chart a) ts) j) := by
  simp [SliceRowRel,high,liftTerms_scale]

theorem sliceRowRel_plus {n : ℕ} (a : Fin (n+1)→ℤ) (k h j : ℤ) (d : ℕ)
    (s t r u : Row) (H : SliceRowRel a k h s t) (J : SliceRowRel a k j r u) :
    SliceRowRel a k ((d:ℤ)*h+j) (plusScaled d s r) (plusScaled d t u) := by
  refine ⟨?_,fun v=>?_⟩
  · simp only [plusScaled,H.1,J.1]
    ring
  · simp only [plusScaled,dot_append,dot_scale,H.2 v,J.2 v,liftTerms_append,liftTerms_scale]
    ring

def useHead (hs : List ℤ) : List Use→Option ℤ
  | [] => some 0
  | (i,d)::us => do
    let h ← hs[i]?
    let t ← useHead hs us
    pure ((d:ℤ)*h+t)

theorem combine_head {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (hs : List ℤ) (src dst : List Row) (M : HeadMatching a k hs src dst)
    (us : List Use) (p : Row) (P : combine src us=some p) :
    ∃ q h,combine dst us=some q ∧ useHead hs us=some h ∧ SliceRowRel a k h p q := by
  induction us generalizing p with
  | nil =>
    cases P
    exact ⟨⟨[],0⟩,0,rfl,rfl,by simp [SliceRowRel,dot,liftTerms]⟩
  | cons u us ih =>
    obtain ⟨i,d⟩ := u
    cases E : src[i]? with
    | none => simp [combine,E] at P
    | some r =>
      cases F : combine src us with
      | none => simp [combine,E,F] at P
      | some s =>
        have T : plusScaled d r s=p := by simpa [combine,E,F] using P
        subst p
        obtain ⟨t,h,I,J,L⟩ := M i r E
        obtain ⟨q,j,C,K,B⟩ := ih s F
        exact ⟨plusScaled d t q,(d:ℤ)*h+j,by simp [combine,I,C],by simp [useHead,J,K],
          sliceRowRel_plus a k h j d r t s q L B⟩

/-- The additional use is exactly one nonnegative multiple of an equation
    row, or nothing when the incoming head coefficient already vanishes. -/
def extraUse (i j : ℕ) (h : ℤ) : List Use :=
  if h=0 then []
  else if 0≤h then [(j,h.toNat)] else [(i,(-h).toNat)]

theorem extraUse_small (i j : ℕ) (h : ℤ) : (extraUse i j h).length≤1 := by
  unfold extraUse
  split <;> (try split) <;> simp

theorem extraUse_math {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ) (base : List Row)
    (E : EquationAt a k i j base) (h : ℤ) :
    ∃ t,combine base (extraUse i j h)=some t ∧ t.rhs= -h*k ∧
      ∀ v : ℕ→ℤ,dot v t.terms= -h*dot v (denseTerms a) := by
  obtain ⟨p,q,I,J,A,B⟩ := E
  have Ar : p.rhs=k := A.1
  have Br : q.rhs= -k := B.1
  have Ap (v : ℕ→ℤ) : dot v p.terms=dot v (denseTerms a) := A.2 v
  have Bp (v : ℕ→ℤ) : dot v q.terms= -(dot v (denseTerms a)) := by
    rw [B.2 v]; simp [negRow,denseRow,dot_scale]
  by_cases D : h=0
  · subst h
    exact ⟨⟨[],0⟩,by simp [extraUse,combine],by simp,by simp [dot]⟩
  · by_cases N : 0≤h
    · refine ⟨plusScaled h.toNat q ⟨[],0⟩,by simp [extraUse,D,N,combine,J],?_,?_⟩
      · simp [plusScaled,Br,Int.toNat_of_nonneg N]
      · intro v
        change dot v (scale (h.toNat:ℤ) q.terms++[])=_
        rw [List.append_nil,dot_scale,Int.toNat_of_nonneg N,Bp]
        ring
    · have H : 0≤ -h := by omega
      refine ⟨plusScaled (-h).toNat p ⟨[],0⟩,by simp [extraUse,D,N,combine,I],?_,?_⟩
      · simp [plusScaled,Ar,Int.toNat_of_nonneg H]
      · intro v
        change dot v (scale ((-h).toNat:ℤ) p.terms++[])=_
        rw [List.append_nil,dot_scale,Int.toNat_of_nonneg H,Ap]

theorem direct_close_valid {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ) (i j : ℕ)
    (hs : List ℤ) (src dst : List Row) (M : HeadMatching a k hs src dst)
    (E : EquationAt a k i j dst) (us : List Use)
    (P : checkTree n src (.close us)=true) :
    ∃ h,useHead hs us=some h ∧ checkTree (n+1) dst (.close (extraUse i j h++us))=true := by
  cases J : combine src us with
  | none => simp [checkTree,J] at P
  | some s =>
    have L : closes s=true := by simpa [checkTree,J] using P
    obtain ⟨r,h,R,H,T⟩ := combine_head a k hs src dst M us s J
    obtain ⟨b,B,B0,B1⟩ := extraUse_math a k i j dst E h
    obtain ⟨q,Q,C,D⟩ := combine_concat dst _ _ b r B R
    have Eq : Equivalent q (lift (chart a) (fun _=>0) s) := by
      refine ⟨?_,fun v=>?_⟩
      · change q.rhs=s.rhs+dot (fun _=>0) (liftTerms (chart a) s.terms)
        rw [dotZero,add_zero,C,B0,T.1]
        ring
      · change dot v q.terms=dot v (liftTerms (chart a) s.terms)
        rw [D v,B1 v,T.2 v]
        ring
    exact ⟨h,H,by simp [checkTree,Q,lifted_closes (chart a) (fun _=>0) s q L Eq]⟩

#print axioms direct_close_valid
end BurningVerified.Symbolic.Refute.Transport
