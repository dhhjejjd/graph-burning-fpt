import SparseSystems

namespace BurningVerified.Symbolic.Guarded
universe u
variable {ι : Type u}
abbrev Var (ι : Type u) := ι ⊕ Formula ι

def boxed (B : ι → ℕ) (v : ι → ℤ) : Prop :=
  ∀ i, -(B i:ℤ) ≤ v i ∧ v i ≤ (B i:ℤ)

def sizeBound (B : ι → ℕ) : Linear ι → ℕ
  | .lit n => n.natAbs
  | .var i => B i
  | .add a b => sizeBound B a + sizeBound B b
  | .sub a b => sizeBound B a + sizeBound B b

theorem sizeBound_ok {B : ι → ℕ} {v : ι → ℤ} (H : boxed B v) (x : Linear ι) :
    -(sizeBound B x:ℤ) ≤ x.eval v ∧ x.eval v ≤ (sizeBound B x:ℤ) := by
  induction x with
  | lit n =>
    simp only [Linear.eval,sizeBound]
    omega
  | var i => exact H i
  | add a b ia ib => simp only [sizeBound,Linear.eval,Int.natCast_add]; omega
  | sub a b ia ib => simp only [sizeBound,Linear.eval,Int.natCast_add]; omega

def z (f : Formula ι) : Linear (Var ι) := .var (.inr f)

def lin (a b : Linear (Var ι)) : SparseRow (Var ι) := compileRow (a,b)

theorem lin_exact (w : Var ι → ℤ) (a b : Linear (Var ι)) :
    (lin a b).holds w ↔ a.eval w ≤ b.eval w := compileRow_exact w (a,b)

def flag (f : Formula ι) : List (SparseRow (Var ι)) :=
  [lin (.lit 0) (z f),lin (z f) (.lit 1)]

def atom (B : ι → ℕ) (a b : Linear ι) : SparseRow (Var ι) :=
  let base := lin (a.rename Sum.inl) (b.rename Sum.inl)
  let M : ℤ := sizeBound B a + (sizeBound B b:ℤ)
  ⟨((.inr (.le a b)),M)::base.terms,base.rhs+M⟩

theorem atom_exact {B : ι → ℕ} {w : Var ι → ℤ} (A : Linear ι) (D : Linear ι) :
    (atom B A D).holds w ↔
      A.eval (w ∘ Sum.inl) - D.eval (w ∘ Sum.inl) +
      (sizeBound B A + (sizeBound B D:ℤ))*w (.inr (.le A D)) ≤
      sizeBound B A + (sizeBound B D:ℤ) := by
  let a := A.rename (Sum.inl : ι → Var ι)
  let b := D.rename (Sum.inl : ι → Var ι)
  let M : ℤ := sizeBound B A + (sizeBound B D:ℤ)
  have E := normal_exact w (.sub a b)
  simp only [Linear.eval] at E
  have EA : a.eval w = A.eval (w ∘ Sum.inl) := Linear.rename_exact _ _ _
  have EB : b.eval w = D.eval (w ∘ Sum.inl) := Linear.rename_exact _ _ _
  rw [EA,EB] at E
  change M*w (.inr (.le A D)) + dot w (normal (.sub a b)).2 ≤
    -(normal (.sub a b)).1+M ↔ _
  dsimp only [M]
  omega

def Holds (w : Var ι → ℤ) (rows : List (SparseRow (Var ι))) : Prop :=
  ∀ row∈rows, row.holds w

@[simp] theorem holds_append (w : Var ι → ℤ) (xs ys : List (SparseRow (Var ι))) :
    Holds w (xs++ys) ↔ Holds w xs ∧ Holds w ys := by
  unfold Holds
  simp only [List.mem_append,or_imp,forall_and]

@[simp] theorem holds_cons (w : Var ι → ℤ) (r : SparseRow (Var ι)) (rs : List (SparseRow (Var ι))) :
    Holds w (r::rs) ↔ r.holds w ∧ Holds w rs := by
  simp [Holds]

@[simp] theorem holds_nil (w : Var ι → ℤ) : Holds w [] := by simp [Holds]

theorem holds_flat (w : Var ι → ℤ) (xs : List (List (SparseRow (Var ι)))) :
    Holds w xs.flatten ↔ ∀ a∈xs,Holds w a := by
  induction xs <;> simp [*]

theorem flag_exact (f : Formula ι) (w : Var ι → ℤ) :
    Holds w (flag f) ↔ w (.inr f)=0 ∨ w (.inr f)=1 := by
  simp only [flag,holds_cons,holds_nil,lin_exact,z,Linear.eval,and_true]
  omega

mutual
  def rows (B : ι → ℕ) : Formula ι → List (SparseRow (Var ι))
    | .le a b => flag (.le a b) ++ [atom B a b]
    | .all fs => flag (.all fs) ++
      (fs.map fun f => lin (z (.all fs)) (z f)) ++ family B fs
    | .any fs => flag (.any fs) ++
      [lin (z (.any fs)) (sumLin (fs.map z))] ++ family B fs
  def family (B : ι → ℕ) : List (Formula ι) → List (SparseRow (Var ι))
    | [] => []
    | f::fs => rows B f ++ family B fs
end

mutual
  theorem rows_flag (B : ι → ℕ) (f : Formula ι) (w : Var ι → ℤ) (H : Holds w (rows B f)) :
      w (.inr f)=0 ∨ w (.inr f)=1 := by
    cases f <;> simp only [rows,holds_append,flag_exact] at H
    · exact H.1
    · exact H.1.1
    · exact H.1.1
end

theorem listbit (xs : List (Formula ι)) (w : Var ι → ℤ)
    (W : ∀ f∈xs, w (.inr f)=0 ∨ w (.inr f)=1) :
    1 ≤ (xs.map fun f => w (.inr f)).sum ↔ ∃ f∈xs, w (.inr f)=1 := by
  induction xs with
  | nil => simp
  | cons f fs ih =>
    have J := ih (fun g G => W g (by simp [G]))
    have N : 0 ≤ (fs.map fun f => w (.inr f)).sum := List.sum_nonneg
      (fun a A => by obtain ⟨g,G,rfl⟩ := List.mem_map.mp A; rcases W g (by simp [G]) with K|K <;> omega)
    rcases W f (by simp) with F|F
    · simp [F,J]
    · simp only [List.map_cons,List.sum_cons,F]
      constructor
      · intro _; exact ⟨f,by simp,F⟩
      · intro _; omega

mutual
  theorem rows_sound (B : ι → ℕ) (f : Formula ι) (w : Var ι → ℤ)
      (H : Holds w (rows B f)) (Active : w (.inr f)=1) : f.holds (w ∘ Sum.inl) := by
    cases f with
    | le a b =>
      have A := ((holds_append _ _ _).mp H).2 (atom B a b) (by simp)
      rw [atom_exact,Active,mul_one] at A
      change a.eval _ ≤ b.eval _
      omega
    | all fs =>
      simp only [rows,holds_append] at H
      apply (holdAll_iff _ _).mpr
      intro f F
      have L := H.1.2 _ (List.mem_map_of_mem F)
      have I := (lin_exact _ _ _).mp L
      change w (.inr (.all fs)) ≤ w (.inr f) at I
      have R := family_sound B fs w H.2 f F
      rcases rows_flag B f w R with K|K
      · omega
      · exact rows_sound B f w R K
    | any fs =>
      simp only [rows,holds_append] at H
      have L := H.1.2 (lin (z (.any fs)) (sumLin (fs.map z))) (by simp)
      have I := (lin_exact _ _ _).mp L
      simp only [sumLin_eval,List.map_map,Function.comp_def,z,Linear.eval,Active] at I
      have W : ∀ f∈fs, w (.inr f)=0 ∨ w (.inr f)=1 :=
        fun f F => rows_flag B f w (family_sound B fs w H.2 f F)
      obtain ⟨f,F,K⟩ := (listbit fs w W).mp I
      exact (holdAny_iff _ _).mpr ⟨f,F,rows_sound B f w (family_sound B fs w H.2 f F) K⟩
  theorem family_sound (B : ι → ℕ) (fs : List (Formula ι)) (w : Var ι → ℤ)
      (H : Holds w (family B fs)) (f : Formula ι) (F : f∈fs) :
      Holds w (rows B f) := by
    cases fs with
    | nil => simp at F
    | cons g gs =>
      have H := (holds_append _ _ _).mp H
      rcases List.mem_cons.mp F with rfl|F
      · exact H.1
      · exact family_sound B gs w H.2 f F
end

mutual
  def truthVal (v : ι → ℤ) : Formula ι → Bool
    | .le a b => decide (a.eval v≤b.eval v)
    | .all fs => truthAll v fs
    | .any fs => truthAny v fs
  def truthAll (v : ι → ℤ) : List (Formula ι) → Bool
    | [] => true
    | f::fs => truthVal v f && truthAll v fs
  def truthAny (v : ι → ℤ) : List (Formula ι) → Bool
    | [] => false
    | f::fs => truthVal v f || truthAny v fs
end

mutual
  theorem truthVal_iff (v : ι → ℤ) (f : Formula ι) : truthVal v f=true ↔ f.holds v := by
    cases f with
    | le a b => simp [truthVal,Formula.holds]
    | all fs => exact truthAll_iff v fs
    | any fs => exact truthAny_iff v fs
  theorem truthAll_iff (v : ι → ℤ) (fs : List (Formula ι)) : truthAll v fs=true ↔ holdAll v fs := by
    cases fs with
    | nil => simp [truthAll,holdAll]
    | cons f fs => simp only [truthAll,Bool.and_eq_true,truthVal_iff,truthAll_iff,holdAll]
  theorem truthAny_iff (v : ι → ℤ) (fs : List (Formula ι)) : truthAny v fs=true ↔ holdAny v fs := by
    cases fs with
    | nil => simp [truthAny,holdAny]
    | cons f fs => simp only [truthAny,Bool.or_eq_true,truthVal_iff,truthAny_iff,holdAny]
end

def value (v : ι → ℤ) (f : Formula ι) : ℤ := if truthVal v f then 1 else 0

def extend (v : ι → ℤ) : Var ι → ℤ
  | .inl i => v i
  | .inr f => value v f

theorem value_bit (v : ι → ℤ) (f : Formula ι) : value v f=0 ∨ value v f=1 := by
  unfold value
  split <;> simp

theorem value_one (v : ι → ℤ) (f : Formula ι) : value v f=1 ↔ f.holds v := by
  simp only [value]
  split <;> simp_all [truthVal_iff]

mutual
  theorem rows_complete {B : ι → ℕ} {v : ι → ℤ} (H : boxed B v) (f : Formula ι) :
      Holds (extend v) (rows B f) := by
    cases f with
    | le a b =>
      simp only [rows,holds_append,flag_exact,holds_cons,holds_nil,and_true,atom_exact]
      refine ⟨value_bit v _,?_⟩
      change a.eval v-b.eval v+_*value v (.le a b) ≤ _
      have A := sizeBound_ok H a
      have D := sizeBound_ok H b
      rcases value_bit v (.le a b) with V|V
      · rw [V,mul_zero]; omega
      · have F := (value_one v _).mp V
        change a.eval v ≤ b.eval v at F
        rw [V,mul_one]; omega
    | all fs =>
      simp only [rows,holds_append,flag_exact]
      refine ⟨⟨value_bit v _,?_⟩,family_complete H fs⟩
      unfold Holds
      simp only [List.forall_mem_map,lin_exact,z,Linear.eval]
      intro f F
      change value v (.all fs) ≤ value v f
      rcases value_bit v (.all fs) with V|V
      · rcases value_bit v f with T|T <;> omega
      · have A := (holdAll_iff _ _).mp ((value_one v _).mp V)
        rw [V,(value_one v _).mpr (A f F)]
    | any fs =>
      simp only [rows,holds_append,flag_exact,holds_cons,holds_nil,and_true,lin_exact,z,sumLin_eval,
        List.map_map,Function.comp_def,Linear.eval]
      refine ⟨⟨value_bit v _,?_⟩,family_complete H fs⟩
      have W : ∀ f∈fs, (extend v) (.inr f)=0 ∨ (extend v) (.inr f)=1 :=
        fun f _ => value_bit v f
      rcases value_bit v (.any fs) with V|V
      · change value v (.any fs) ≤ _
        rw [V]
        apply List.sum_nonneg
        intro i I
        obtain ⟨f,F,rfl⟩ := List.mem_map.mp I
        rcases W f F with T|T <;> omega
      · change value v (.any fs) ≤ _
        rw [V]
        obtain ⟨f,F,T⟩ := (holdAny_iff _ _).mp ((value_one v _).mp V)
        exact (listbit fs (extend v) W).mpr ⟨f,F,(value_one v _).mpr T⟩
  theorem family_complete {B : ι → ℕ} {v : ι → ℤ} (H : boxed B v) (fs : List (Formula ι)) :
      Holds (extend v) (family B fs) := by
    cases fs with
    | nil => exact holds_nil _
    | cons f fs => exact (holds_append _ _ _).mpr ⟨rows_complete H f,family_complete H fs⟩
end

def encode (B : ι → ℕ) (f : Formula ι) : List (SparseRow (Var ι)) :=
  lin (.lit 1) (z f) :: rows B f

theorem encode_sound {B : ι → ℕ} {f : Formula ι} {w : Var ι → ℤ}
    (S : Holds w (encode B f)) : f.holds (w ∘ Sum.inl) := by
  obtain ⟨R,F⟩ := (holds_cons _ _ _).mp S
  have Z := (lin_exact _ _ _).mp R
  change 1≤w (.inr f) at Z
  exact rows_sound B f w F (by rcases rows_flag B f w F with E|E <;> omega)

theorem encode_complete {B : ι → ℕ} {f : Formula ι} {v : ι → ℤ}
    (H : boxed B v) (F : f.holds v) : Holds (extend v) (encode B f) := by
  refine (holds_cons _ _ _).mpr ⟨(lin_exact _ _ _).mpr ?_,rows_complete H f⟩
  change 1≤value v f
  rw [(value_one v _).mpr F]

#print axioms encode_sound
#print axioms encode_complete
end BurningVerified.Symbolic.Guarded
