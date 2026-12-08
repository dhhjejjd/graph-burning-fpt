import BinaryRefill

namespace BurningRefill
open BurningOrdinary

def put (a b : ℕ) (lr : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (a::lr.1,b::lr.2)

def runBinary : ℕ → List (ℕ×ℕ) → ℕ → List ℕ × List ℕ
  | 0,_,_ => ([],[])
  | _+1,[],_ => ([],[])
  | n+1,(a,b)::ps,t =>
    if t≤2^n-1 then put a b (runBinary n ps t)
    else put b a (runBinary n ps (t-(b-a)))

def refillGood (ps : List (ℕ×ℕ)) (x : ℕ) (out : List ℕ × List ℕ) : Prop :=
  (out.1++out.2).Perm (endpoints ps) ∧ mass odd out.1 = baseline ps + 2*x

theorem runBinary_ok (n : ℕ) (ps : List (ℕ×ℕ))
    (shape : differences ps=binarySteps n) (good : ∀ z∈ps,z.1≤z.2)
    (t : ℕ) (T : t≤2^n-1) : refillGood ps t (runBinary n ps t) := by
  induction n generalizing ps t with
  | zero =>
    cases ps with
    | nil =>
      refine ⟨.nil,?_⟩
      have E : t=0 := by omega
      simp [E,runBinary,baseline]
    | cons z zs => simp [differences,binarySteps] at shape
  | succ n ih =>
    cases ps with
    | nil => simp [differences,binarySteps] at shape
    | cons z ps =>
      obtain ⟨a,b⟩ := z
      simp only [differences,List.map_cons,binarySteps,List.cons.injEq] at shape
      obtain ⟨step,tail⟩ := shape
      have Or : a≤b := good (a,b) (by simp)
      have P : 0<2^n := Nat.two_pow_pos _
      rw [Nat.pow_succ] at T
      by_cases c : t≤2^n-1
      · obtain ⟨perm,bal⟩ := ih ps tail (fun z Z => good z (by simp [Z])) t c
        simp only [runBinary,if_pos c,refillGood,put]
        exact ⟨(place_ends a b _ _).trans (List.Perm.cons _ (List.Perm.cons _ perm)),by
          simp [baseline,bal,Nat.add_assoc]⟩
      · obtain ⟨perm,bal⟩ :=
          ih ps tail (fun z Z => good z (by simp [Z])) (t-(b-a)) (by omega)
        simp only [runBinary,if_neg c,refillGood,put]
        refine ⟨((place_ends b a _ _).trans (List.Perm.swap a b _)).trans
          (List.Perm.cons _ (List.Perm.cons _ perm)),?_⟩
        simp [baseline,bal,odd]
        omega

def joinOut (a b : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (a.1++b.1,a.2++b.2)

theorem joinOut_good {ps qs : List (ℕ×ℕ)} {t u : ℕ} {L R : List ℕ × List ℕ}
    (A : refillGood ps t L) (B : refillGood qs u R) :
    refillGood (ps++qs) (t+u) (joinOut L R) := by
  refine ⟨?_,?_⟩
  · have M : (R.1++L.2).Perm (L.2++R.1) := List.perm_append_comm
    have T := ((M.append_right R.2).append_left L.1)
    have S := A.1.append B.1
    simp only [joinOut,endpoints,List.flatMap_append,List.append_assoc] at T S ⊢
    exact T.trans S
  · simp [joinOut,baseline,A.2,B.2]
    omega

def runBlocks (n : ℕ) : List (List (ℕ×ℕ)) → ℕ → List ℕ × List ℕ
  | [],_ => ([],[])
  | ps::tail,t =>
    let u := min t (2^n-1)
    joinOut (runBinary n ps u) (runBlocks n tail (t-u))

theorem runBlocks_ok (n : ℕ) (bs : List (List (ℕ×ℕ))) (x : ℕ)
    (W : ∀ ps∈bs,differences ps=binarySteps n ∧ ∀ z∈ps,z.1≤z.2)
    (X : x≤bs.length*(2^n-1)) : refillGood bs.flatten x (runBlocks n bs x) := by
  induction bs generalizing x with
  | nil =>
    have E : x=0 := by simpa using X
    subst x
    exact ⟨.nil,rfl⟩
  | cons a as ih =>
    let u := min x (2^n-1)
    have A := W a (by simp)
    have B := runBinary_ok n a A.1 A.2 u (Nat.min_le_right _ _)
    have T : x-u ≤ as.length*(2^n-1) := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at X
      change x-min x (2^n-1) ≤ _
      omega
    have R := ih (x-u) (fun ps M => W ps (by simp [M])) T
    have Eq : u+(x-u)=x := by dsimp [u]; omega
    simpa only [Eq,runBlocks,List.flatten_cons] using joinOut_good B R

/-- The adjustment value is the increment over the small endpoints. -/
def runGadget (n z x : ℕ) (bs : List (List (ℕ×ℕ))) : List ℕ × List ℕ :=
  if x%2=0 then
    let lr := runBlocks n bs (x/2)
    (lr.1,z::lr.2)
  else
    let lr := runBlocks n bs ((x-odd z)/2)
    (z::lr.1,lr.2)

theorem runGadget_ok (n K z x : ℕ) (bs : List (List (ℕ×ℕ)))
    (W : ∀ ps∈bs,differences ps=binarySteps n ∧ ∀ y∈ps,y.1≤y.2)
    (twelve : bs.length=12) (power : K=2*2^n) (large : 16≤K)
    (low : odd z<K) (lower : 3*K≤x) (upper : x≤7*K) :
    ((runGadget n z x bs).1++(runGadget n z x bs).2).Perm (z::endpoints bs.flatten) ∧
      mass odd (runGadget n z x bs).1=baseline bs.flatten+x := by
  have Top : x≤2*(bs.length*(2^n-1)) := by rw [twelve]; omega
  by_cases H : x%2=0
  · have R := runBlocks_ok n bs (x/2) W (by omega)
    refine ⟨?_,?_⟩
    · simp only [runGadget,if_pos H]
      exact List.perm_middle.trans (List.Perm.cons _ R.1)
    · simp only [runGadget,if_pos H]
      have B := R.2
      omega
  · have R := runBlocks_ok n bs ((x-odd z)/2) W (by omega)
    refine ⟨?_,?_⟩
    · simp only [runGadget,if_neg H]
      exact List.Perm.cons _ R.1
    · simp only [runGadget,if_neg H,mass_cons]
      have B := R.2
      have M : odd z%2=1 := by unfold odd; omega
      omega

#print axioms runGadget_ok
end BurningRefill
