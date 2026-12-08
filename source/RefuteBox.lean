import RefuteGraph

namespace BurningVerified.Symbolic.Refute
open Corridors Compact HistoryIO

def boxRows (w : ℕ) (B : ℕ → ℕ) : List Row :=
  (List.range w).flatMap (fun j => [lowerRow j (-(B j : ℤ)), upperRow j (B j)])

def addBox (A : Numbered) (B : ℕ → ℕ) : Numbered :=
  ⟨A.width,A.rows++boxRows A.width B⟩

theorem upperRow_iff (v : ℕ → ℤ) (j : ℕ) (z : ℤ) :
    (upperRow j z).holds v ↔ v j≤z := by
  simp [upperRow,SparseRow.holds,dot]

theorem lowerRow_iff (v : ℕ → ℤ) (j : ℕ) (z : ℤ) :
    (lowerRow j z).holds v ↔ z≤v j := by
  simp [lowerRow,SparseRow.holds,dot]

theorem check_addBox_iff (A : Numbered) (B : ℕ → ℕ) (ss : List ℤ) :
    Symbolic.check (addBox A B) ss=true ↔ Symbolic.check A ss=true ∧
      ∀ j<A.width, -(B j:ℤ) ≤ modelVal ss j ∧ modelVal ss j≤(B j:ℤ) := by
  simp only [Symbolic.check_iff,addBox,List.forall_mem_append,boxRows,List.forall_mem_flatMap,
    List.mem_range,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    lowerRow_iff,upperRow_iff,and_assoc]
  simp

def wellScoped (width : ℕ) (rs : List Row) : Prop :=
  ∀ r∈rs, ∀ t∈r.terms, t.1<width

theorem scoped_addBox (A : Numbered) (B : ℕ → ℕ) (W : wellScoped A.width A.rows) :
    wellScoped (addBox A B).width (addBox A B).rows := by
  intro r R t T
  change t.1<A.width
  rcases List.mem_append.mp R with M|M
  · exact W r M t T
  · obtain ⟨j,J,M⟩ := List.mem_flatMap.mp M
    simp only [List.mem_cons,List.not_mem_nil,or_false] at M
    rcases M with rfl|rfl <;>
      simp_all [lowerRow,upperRow]

def varBound {h c q : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    (i : Guarded.Var (Base q c)) : ℕ :=
  match i with
  | .inl z => bound G m z
  | .inr _ => 1

def columnBound {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    (C : Choice h c) (j : ℕ) : ℕ :=
  (((labels (caseRows G m C))[j]?).map (varBound G m)).getD 0

def boxCase {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ) (C : Choice h c) : Numbered :=
  let names := labels (caseRows G m C)
  let A := caseNumbered G m C
  addBox A (fun j => ((names[j]?).map (varBound G m)).getD 0)

theorem boxCase_scoped {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    (C : Choice h c) : wellScoped (boxCase G m C).width (boxCase G m C).rows :=
  scoped_addBox _ _ (fun _ R _ T => column_valid (caseRows G m C) R T)

def boxedSystems (P : GraphInput) : List Numbered :=
  (choices P.h P.c).map (boxCase P.net P.m)

theorem extend_box {h c q : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    (v : Base q c → ℤ) (H : Guarded.boxed (bound G m) v) :
    Guarded.boxed (varBound G m) (Guarded.extend v) := by
  intro i
  cases i with
  | inl j => exact H j
  | inr f =>
    rcases Guarded.value_bit v f with V|V <;>
      change -(1:ℤ) ≤ Guarded.value v f ∧ Guarded.value v f ≤ 1 <;> simp [V]

theorem boxCase_complete {h c : ℕ} (G : Corridors (Fin h) (Fin c)) (m : ℕ)
    (C : Choice h c) {v : Base C.q c → ℤ} (B : Guarded.boxed (bound G m) v)
    (H : (compactF G m C.tag C.order C.cut).holds v) :
    ∃ xs, Symbolic.check (boxCase G m C) xs=true := by
  let rs := caseRows G m C
  let w := Guarded.extend v
  have E : ∀ r∈rs,r.holds w := Guarded.encode_complete B H
  have V := normalized_model_complete rs w E
  let xs := (labels rs).map w
  refine ⟨xs,(check_addBox_iff _ _ _).mpr ⟨V,?_⟩⟩
  intro j _
  change -(columnBound G m C j:ℤ) ≤ modelVal xs j ∧
    modelVal xs j ≤ (columnBound G m C j:ℤ)
  have X : modelVal xs j=((labels rs)[j]?.map w).getD 0 := by
    simp [modelVal,xs,List.getElem?_map]
  rw [X]
  change -(((labels rs)[j]?.map (varBound G m)).getD 0:ℤ) ≤ _ ∧ _ ≤
    (((labels rs)[j]?.map (varBound G m)).getD 0:ℤ)
  cases L : (labels rs)[j]? with
  | none => simp
  | some i => simpa only [Option.map_some,Option.getD_some] using extend_box G m v B i

/-- Adding finite boxes preserves the GRAPH decision problem. We do not
    assume it preserves every solution or even every case individually. -/
theorem boxedSystems_iff (P : GraphInput) :
    (∃ N∈boxedSystems P, ∃ xs, Symbolic.check N xs=true) ↔
      ∃ M, P.accept M=true := by
  constructor
  · rintro ⟨N,M,xs,X⟩
    obtain ⟨C,U,rfl⟩ := List.mem_map.mp M
    obtain ⟨j,J⟩ := List.mem_iff_getElem?.mp U
    refine ⟨⟨j,xs⟩,?_⟩
    have I : P.systems[j]?=some (caseNumbered P.net P.m C) := by
      simp [IO.Input.systems,numbered_has_choices,List.getElem?_map,J]
    simpa [IO.Input.accept,I] using ((check_addBox_iff _ _ _).mp X).1
  · rintro ⟨M,A⟩
    let G := P.net
    have F := (corridor_branch_iff G (.mark P.mark0)).mp (P.checked_iff.mp ⟨M,A⟩)
    obtain ⟨q,Q,tag,order,k,K,T,x,r,d,xs,H,J⟩ :=
      normal_branch_of_symbolic G (normal_symbolic G (.mark P.mark0) ((branch_feasible_iff G).mp F))
    let C : Choice P.h P.c := ⟨q,tag,order,k⟩
    have CM : C∈choices P.h P.c := by
      simp only [choices,List.mem_flatMap,List.mem_map]
      exact ⟨q,List.mem_range.mpr (by omega),tag,mem_layouts tag,order,
        List.mem_permutations.mpr T,k,List.mem_range.mpr (by omega),rfl⟩
    let v := valuation x r d xs
    have E : (slots P.m k).map (List.map (rowEval v))=xs :=
      valuation_rows J.2.2.2.1.shape x r d
    have Y : (affineF G P.m tag order k).holds v :=
      (affineF_exact G P.m tag order k v).mpr (by rwa [E])
    have X := assignment_box G (valuation_bounded G J H)
    exact ⟨boxCase G P.m C,List.mem_map.mpr ⟨C,CM,rfl⟩,
      boxCase_complete G P.m C X (compact_complete G Y)⟩

def checkBoxed (P : GraphInput) (ps : List Proof) : Bool :=
  scan (boxCase P.net P.m) (choices P.h P.c) ps

theorem checkBoxed_sound (P : GraphInput) (ps : List Proof) (H : checkBoxed P ps=true) :
    ¬∃ M, P.accept M=true := by
  intro A
  obtain ⟨N,R,ss,S⟩ := (boxedSystems_iff P).mpr A
  obtain ⟨C,U,rfl⟩ := List.mem_map.mp R
  exact scan_sound _ _ _ H _ U ⟨ss,S⟩

#print axioms boxedSystems_iff
#print axioms checkBoxed_sound
end BurningVerified.Symbolic.Refute
