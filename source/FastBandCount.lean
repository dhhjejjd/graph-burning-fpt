import BandCompiler

namespace BurningVerified.Symbolic

variable {h c q p : ℕ} (G : Corridors (Fin h) (Fin c))

private theorem flatMap_length_le {α β : Type*} (s : List α) (f : α→List β) (K : ℕ)
    (W : ∀ x∈s, (f x).length≤K) : (s.flatMap f).length≤s.length*K := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have A := W x List.mem_cons_self
    have B := ih (fun y Y => W y (List.mem_cons_of_mem _ Y))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem markerMenu_count (tag : Fin q→Tag h c) (a : Fin h) :
    (markerMenu (p:=p) G tag a).length ≤ 2*q := by
  unfold markerMenu
  calc
    _ ≤ (List.finRange q).length*2 := flatMap_length_le _ _ 2 (by
      intro i _
      simpa [markOptions] using routes_count G (tag i) a)
    _ = _ := by simp [Nat.mul_comm]

theorem contactMenu_count (tag : Fin q→Tag h c) (i : Fin q) :
    (contactMenu (p:=p) G tag i).length ≤ 2*h := by
  unfold contactMenu
  calc
    _ ≤ (List.finRange h).length*2 := flatMap_length_le _ _ 2 (by
      intro a _
      simpa [markOptions] using routes_count G (tag i) a)
    _ = _ := by simp [Nat.mul_comm]

theorem sideMenu_count (tag : Fin q→Tag h c) (e : Fin c) (side : Bool) (j : Fin p) (k : Fin 3) :
    (sideMenu G tag e side j k).length ≤ 1+3*q := by
  unfold sideMenu
  have H := flatMap_length_le (List.finRange q) (fun i => sideOptions G tag i e side j k)
    3 (fun i _ => sideOptions_count G tag i e side j k)
  simp only [List.length_finRange] at H
  simp only [List.length_append,List.length_singleton]
  omega

theorem chooseMenus_count {ι : Type*} (ms : List (List (List (Guard ι)))) :
    (chooseMenus ms).length = (ms.map List.length).prod := by
  induction ms with
  | nil => rfl
  | cons a as ih =>
    simp only [chooseMenus,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate,Nat.nsmul_eq_mul,List.map_cons,List.prod_cons,ih]

private theorem listProd_count {α : Type*} (l : List α) (f : α→ℕ) (B : ℕ)
    (A : ∀ x∈l, f x≤B) : (l.map f).prod≤B^l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ']
    exact Nat.mul_le_mul (A a List.mem_cons_self) (ih (fun x X => A x (List.mem_cons_of_mem _ X)))

theorem geometry_width_bound (tag : Fin q→Tag h c) (edges : Fin p→Fin c) :
    (chooseMenus (geometryMenus G tag edges)).length ≤ (1+3*(h+q))^(h+q+2*p) := by
  rw [chooseMenus_count,←geometryMenus_count G tag edges]
  apply listProd_count
  intro x X
  simp only [geometryMenus,List.mem_append,List.mem_ofFn] at X
  rcases X with ((⟨a,rfl⟩|⟨i,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩
  · have H := markerMenu_count (p:=p) G tag a; omega
  · have H := contactMenu_count (p:=p) G tag i; omega
  · have H := sideMenu_count G tag (edges j) false j 0; omega
  · have H := sideMenu_count G tag (edges j) true j 1; omega

#print axioms chooseMenus_count
#print axioms geometry_width_bound

end BurningVerified.Symbolic
