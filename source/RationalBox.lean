import RationalChart
open scoped BigOperators
set_option maxHeartbeats 2200000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def BoundedRelaxation (A : Numbered) : Prop :=
  ∃ b : ℚ, 0≤b ∧ ∀ v, System v A.rows → ∀ i<A.width,|v i|≤b

def weightAbs (ts : List (Term ℕ)) : ℚ := (ts.map (fun t=>(t.2.natAbs:ℚ))).sum

theorem abs_weight_nonneg (ts : List (Term ℕ)) : 0≤weightAbs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact add_nonneg (by positivity) ih

theorem abs_lin_le (ts : List (Term ℕ)) (v : ℕ→ℚ) (b : ℚ)
    (H : ∀ t∈ts, |v t.1|≤b) : |lin v ts|≤weightAbs ts*b := by
  induction ts with
  | nil => simp [lin,weightAbs]
  | cons t ts ih =>
    change |(t.2:ℚ)*v t.1+lin v ts|≤((t.2.natAbs:ℚ)+weightAbs ts)*b
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun u U=>H u (List.mem_cons_of_mem _ U))))
    rw [abs_mul,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (H t (by simp)) (by positivity)

theorem BoundedRelaxation.push {A B : Numbered}
    (W : A.width=B.width) (E : ∀ r∈A.rows,r∈B.rows) (G : BoundedRelaxation A) :
    BoundedRelaxation B := by
  obtain ⟨b,H,T⟩ := G
  exact ⟨b,H,fun v V i I=>T v (fun r R=>V r (E r R)) i (W.symm ▸ I)⟩

def chartWeight {n : ℕ} (a : Fin (n+1)→ℤ) : ℚ :=
  ∑ j : Fin n,weightAbs (chart a j.val)

theorem chartWeight_nonneg {n : ℕ} (a : Fin (n+1)→ℤ) : 0≤chartWeight a := by
  exact Finset.sum_nonneg (fun i _=>abs_weight_nonneg (chart a i.val))

theorem child_bounded {n : ℕ} (a : Fin (n+1)→ℤ) (k : ℤ)
    (base : List Row) (W : wellScoped (n+1) base)
    (G : BoundedRelaxation ⟨n+1,base⟩) : BoundedRelaxation (childSystem a k base) := by
  obtain ⟨b,H,T⟩ := G
  refine ⟨chartWeight a*b,mul_nonneg (chartWeight_nonneg a) H,?_⟩
  intro v V j J
  let i : Fin n := ⟨j,J⟩
  have K := child_rational_recovers a k base W v V
  have E := abs_lin_le (chart a j) (inverseLift a k v) b
    (fun t U=>T _ K _ (chart_scope a j J t U))
  have C : weightAbs (chart a j)≤chartWeight a :=
    Finset.single_le_sum (fun (s : Fin n) _=>abs_weight_nonneg (chart a s.val)) (Finset.mem_univ i)
  have Q := inverse_chart_q a k v i
  change lin (inverseLift a k v) (chart a j)=v j at Q
  rw [Q] at E
  exact E.trans (mul_le_mul_of_nonneg_right C H)

theorem RationalBand.bounded_endpoints (B : RationalBand) (b : ℚ)
    (H : ∀ x,B.Contains x → |x|≤b) (X : ∃ x,B.Contains x) :
    ∃ lo hi,B.finiteLevels=some (lo,hi) := by
  obtain ⟨x,X⟩ := X
  cases E : B.lower with
  | none =>
    let y := min x (-b-1)
    have Y : B.Contains y := by
      refine ⟨X.1,?_,fun u U=>(min_le_left _ _).trans (X.2.2 u U)⟩
      simp [E]
    have Z := (abs_le.mp (H y Y)).1
    have M := min_le_right x (-b-1)
    dsimp [y] at Z
    linarith
  | some l =>
    cases F : B.upper with
    | none =>
      let y := max x (b+1)
      have Y : B.Contains y := by
        refine ⟨X.1,fun z Z=>(X.2.1 z Z).trans (le_max_left _ _),?_⟩
        simp [F]
      have Z := (abs_le.mp (H y Y)).2
      have M := le_max_right x (b+1)
      dsimp [y] at Z
      linarith
    | some u => exact ⟨ceilR l,u.floor,by simp [RationalBand.finiteLevels,E,F]⟩

theorem bounded_finiteLevels (A : Numbered) (ts : List (Term ℕ))
    (G : BoundedRelaxation A) (W : wellScoped A.width A.rows) (S : ∀ t∈ts,t.1<A.width)
    (F : (directionBand A ts).empty=false) :
    ∃ lo hi,(directionBand A ts).finiteLevels=some (lo,hi) := by
  obtain ⟨b,H,T⟩ := G
  apply RationalBand.bounded_endpoints _ (weightAbs ts*b)
  · intro x X
    obtain ⟨v,V,E⟩ := (directionBand_exact A ts W S x).mp X
    exact E ▸ abs_lin_le ts v b (fun t U=>T v V _ (S t U))
  · by_contra Z
    have E := (RationalBand.empty_exact _).mpr Z
    simp [F] at E

#print axioms child_bounded
#print axioms bounded_finiteLevels
end BurningVerified.Symbolic.Refute.Transport
