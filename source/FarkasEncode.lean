import FarkasBridge
open scoped BigOperators
set_option maxHeartbeats 4650000
namespace BurningVerified.Symbolic.Refute.Transport
open Fourier

def encodedUses {n : ℕ} {rs : List Row} (idx : Fin n→Fin rs.length) (w : Fin n→ℕ) : List Use :=
  (List.finRange n).map fun i=>((idx i).val,w i)

def augmentedMany (n : ℕ) {rs : List Row} (js : List (Fin rs.length×ℕ)) : Fin (n+1)→ℚ :=
  (js.map fun z=>(z.2:ℚ) • augmentedRow n (rs.get z.1)).sum

theorem combine_encodedMany (n : ℕ) (rs : List Row) (js : List (Fin rs.length×ℕ)) :
    ∃ r,combine rs (js.map fun z=>(z.1.val,z.2))=some r ∧ augmentedRow n r=augmentedMany n js := by
  induction js with
  | nil =>
    refine ⟨⟨[],0⟩,rfl,?_⟩
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [augmentedRow,augmentedMany,coeffOf,coeff]
  | cons a as ih =>
    obtain ⟨r,R,E⟩ := ih
    have J : rs[a.1.val]?=some (rs.get a.1) := by rw [List.getElem?_eq_getElem a.1.isLt]; rfl
    refine ⟨plusScaled a.2 (rs.get a.1) r,by simp only [List.map_cons,combine,J,R],?_⟩
    rw [augmentedRow_plusScaled,E]
    rfl

theorem combine_encoded (n : ℕ) {rs : List Row} {s : ℕ} (idx : Fin s→Fin rs.length) (w : Fin s→ℕ) :
    ∃ r,combine rs (encodedUses idx w)=some r ∧
      augmentedRow n r=∑ i,(w i:ℚ) • augmentedRow n (rs.get (idx i)) := by
  let js := List.ofFn fun i=>(idx i,w i)
  obtain ⟨r,R,E⟩ := combine_encodedMany n rs js
  refine ⟨r,?_,?_⟩
  · simpa [encodedUses,js,List.ofFn_eq_map,List.map_map,Function.comp_def] using R
  · rw [E]
    simp [augmentedMany,js,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem combine_scope (n : ℕ) (rs : List Row) (us : List Use) (r : Row)
    (W : wellScoped n rs) (H : combine rs us=some r) : ∀ t∈r.terms,t.1<n := by
  induction us generalizing r with
  | nil => cases H; simp
  | cons u us ih =>
    obtain ⟨i,k⟩ := u
    cases X : rs[i]? with
    | none => simp [combine,X] at H
    | some row =>
      cases Y : combine rs us with
      | none => simp [combine,X,Y] at H
      | some q =>
        have E : plusScaled k row q=r := by simpa [combine,X,Y] using H
        subst r
        intro t T
        change t∈scale (k:ℤ) row.terms++q.terms at T
        rcases List.mem_append.mp T with T|T
        · obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
          exact W row (List.mem_of_getElem? X) u U
        · exact ih _ Y t T

theorem weighted_encoded_close (A : Numbered) (W : wellScoped A.width A.rows)
    {s : ℕ} (j : Fin s→Fin A.rows.length) (w : Fin s→ℕ) (c : ℕ) (C : 0<c)
    (E : ∑ i,(w i:ℚ) • augmentedRow A.width (A.rows.get (j i))=
      (c:ℚ) • contradictionVector A.width) :
    checkNumbered A (.close (encodedUses j w))=true := by
  obtain ⟨r,R,T⟩ := combine_encoded A.width j w
  have U := T.trans E
  have Neg : r.rhs<0 := by
    have H := congrFun U 0
    change (r.rhs:ℚ)=(c:ℚ)*(-1) at H
    have Hc : (0:ℚ)<(c:ℚ) := by exact_mod_cast C
    have P : (r.rhs:ℚ)<0 := by linarith only [H,Hc]
    exact_mod_cast P
  have Q (i : Fin A.width) : coeffOf A.width r.terms i=0 := by
    have H := congrFun U i.succ
    change (coeffOf A.width r.terms i:ℚ)=(c:ℚ)*0 at H
    rw [mul_zero] at H
    exact_mod_cast H
  have G : ∀ v,dot v r.terms=0 := by
    intro v
    rw [sparse_dot _ (combine_scope _ _ _ _ W R)]
    unfold _root_.BurningVerified.Symbolic.Refute.Lattice.form
    simp [Q]
  have H := closes_of_constant r G Neg
  unfold checkNumbered
  change (scopeCheck A.width A.rows && checkTree A.width A.rows (.close (encodedUses j w)))=true
  simp [(scoped_exact _ _).mpr W,checkTree,R,H]

#print axioms weighted_encoded_close
end BurningVerified.Symbolic.Refute.Transport
