import DualIntegral
set_option maxHeartbeats 800000
namespace BurningVerified.Symbolic.Refute.Spatial
open Fourier Transport

structure Frame where
  a : Q3
  b : Q3
  c : Q3

def Frame.det (f : Frame) : ℚ := dotQ f.c (cross f.a f.b)

def findFrame (ds : List Q3) : Q3 ⊕ Frame :=
  match ds.find? (fun a=>decide (a≠(0,0,0))) with
  | none => .inl (1,0,0)
  | some a =>
    match ds.find? (fun b=>decide (cross a b≠(0,0,0))) with
    | none => .inl (tangent a)
    | some b =>
      match ds.find? (fun c=>decide (dotQ c (cross a b)≠0)) with
      | none => .inl (cross a b)
      | some c => .inr ⟨a,b,c⟩

theorem findFrame_exact (ds : List Q3) :
    match findFrame ds with
    | .inl n => n≠(0,0,0) ∧ ∀ d∈ds,dotQ d n=0
    | .inr f => f.a∈ds ∧ f.b∈ds ∧ f.c∈ds ∧ f.det≠0 := by
  unfold findFrame
  cases A : ds.find? (fun a=>decide (a≠(0,0,0))) with
  | none =>
    refine ⟨by decide,?_⟩
    intro d D
    have E : d=(0,0,0) := by simpa using (List.find?_eq_none.mp A) d D
    simp [E,dotQ]
  | some a =>
    have AN : a≠(0,0,0) := of_decide_eq_true (List.find?_some (p:=fun x : Q3 => decide (x≠(0,0,0))) A)
    cases B : ds.find? (fun b=>decide (cross a b≠(0,0,0))) with
    | none =>
      simp only [B]
      refine ⟨tangent_nz a,?_⟩
      intro d D
      by_contra N
      have X := cross_independent a d (tangent a) AN (tangent_zero a) N
      have E : cross a d=(0,0,0) := by simpa using (List.find?_eq_none.mp B) d D
      exact X E
    | some b =>
      cases C : ds.find? (fun c=>decide (dotQ c (cross a b)≠0)) with
      | none =>
        simp only [B,C]
        refine ⟨of_decide_eq_true (List.find?_some (p:=fun x : Q3 => decide (cross a x≠(0,0,0))) B),?_⟩
        intro d D
        simpa using (List.find?_eq_none.mp C) d D
      | some c =>
        simp only [B,C]
        exact ⟨List.mem_of_find?_eq_some A,List.mem_of_find?_eq_some B,
          List.mem_of_find?_eq_some C,of_decide_eq_true (List.find?_some (p:=fun x : Q3 => decide (dotQ x (cross a b)≠0)) C)⟩

def size (x : Q3) : ℚ := |x.1|+|x.2.1|+|x.2.2|

theorem size_bounds (x : Q3) : |x.1|≤size x ∧ |x.2.1|≤size x ∧ |x.2.2|≤size x := by
  unfold size
  have A := abs_nonneg x.1
  have B := abs_nonneg x.2.1
  have C := abs_nonneg x.2.2
  exact ⟨by linarith,by linarith,by linarith⟩

def Frame.cofSum (f : Frame) : ℚ :=
  size (cross f.b f.c)+size (cross f.c f.a)+size (cross f.a f.b)

def Frame.radius (f : Frame) (k : ℕ) : ℕ :=
  (ceilR ((k:ℚ)*f.cofSum/|f.det|)).toNat

theorem cram_bound (k a b c x y z wa wb wc lhs det : ℚ) (K : 0≤k)
    (A : |a|≤k) (B : |b|≤k) (C : |c|≤k)
    (X : |x|≤wa) (Y : |y|≤wb) (Z : |z|≤wc)
    (D : det≠0) (E : lhs*det=a*x+b*y+c*z) :
    |lhs| ≤ k*(wa+wb+wc)/|det| := by
  apply (le_div_iff₀ (abs_pos.mpr D)).mpr
  rw [← abs_mul,E]
  calc
    _ ≤ |a*x+b*y|+|c*z| := abs_add_le _ _
    _ ≤ |a*x|+|b*y|+|c*z| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ k*wa+k*wb+k*wc := by
      rw [abs_mul,abs_mul,abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul A X (abs_nonneg x) K)
        (mul_le_mul B Y (abs_nonneg y) K))
        (mul_le_mul C Z (abs_nonneg z) K)
    _ = _ := by ring

theorem radius_bound (ds : List Q3) (f : Frame) (k : ℕ) (x : Q3)
    (A : f.a∈ds) (B : f.b∈ds) (C : f.c∈ds) (D : f.det≠0)
    (N : Narrow ds (k:ℚ) x) :
    |x.1|≤(f.radius k:ℚ) ∧ |x.2.1|≤(f.radius k:ℚ) ∧ |x.2.2|≤(f.radius k:ℚ) := by
  let a := dotQ f.a x
  let b := dotQ f.b x
  let c := dotQ f.c x
  let u := cross f.b f.c
  let v := cross f.c f.a
  let w := cross f.a f.b
  have K : (0:ℚ)≤k := Nat.cast_nonneg _
  let R := (k:ℚ)*f.cofSum/|f.det|
  have siz (v : Q3) : 0≤size v := by
    unfold size
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have R0 : 0≤R := div_nonneg (mul_nonneg K
    (add_nonneg (add_nonneg (siz _) (siz _)) (siz _))) (abs_nonneg _)
  have C0 : 0≤ceilR R := by exact_mod_cast R0.trans (ceilR_sandwich R).2
  have G : R≤(f.radius k:ℚ) := by
    change R≤((ceilR R).toNat:ℚ)
    have J : ((ceilR R).toNat:ℤ)=ceilR R := Int.toNat_of_nonneg C0
    have L : ((ceilR R).toNat:ℚ)=(ceilR R:ℚ) := by exact_mod_cast J
    rw [L]
    exact (ceilR_sandwich R).2
  have T1 : x.1*f.det=a*u.1+b*v.1+c*w.1 := by
    unfold a b c u v w Frame.det dotQ cross
    ring
  have T2 : x.2.1*f.det=a*u.2.1+b*v.2.1+c*w.2.1 := by
    unfold a b c u v w Frame.det dotQ cross
    ring
  have T3 : x.2.2*f.det=a*u.2.2+b*v.2.2+c*w.2.2 := by
    unfold a b c u v w Frame.det dotQ cross
    ring
  refine ⟨?_,?_,?_⟩
  · exact (cram_bound _ _ _ _ _ _ _ _ _ _ _ _ K (N _ A).le (N _ B).le (N _ C).le
        (size_bounds u).1 (size_bounds v).1 (size_bounds w).1 D T1).trans G
  · exact (cram_bound _ _ _ _ _ _ _ _ _ _ _ _ K (N _ A).le (N _ B).le (N _ C).le
        (size_bounds u).2.1 (size_bounds v).2.1 (size_bounds w).2.1 D T2).trans G
  · exact (cram_bound _ _ _ _ _ _ _ _ _ _ _ _ K (N _ A).le (N _ B).le (N _ C).le
        (size_bounds u).2.2 (size_bounds v).2.2 (size_bounds w).2.2 D T3).trans G

#print axioms findFrame_exact
#print axioms radius_bound
end BurningVerified.Symbolic.Refute.Spatial
