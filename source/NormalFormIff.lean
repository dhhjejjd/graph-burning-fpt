import CorridorCapacity

namespace BurningVerified.Corridors
variable {h c m : Nat} (G : Corridors (Fin h) (Fin c))

def capacity (i : Fin m) : Nat := 2*i.val+1

/-- Query the center coordinate assigned to a radius by filling a gap in
    list order. The final block may be shorter than its ball capacity. -/
def packedCenter (i : Fin m) : List (Fin m) → Nat → Nat → Option Nat
  | [], _, _ => none
  | a::rest, start, n =>
    let w := min n (capacity a)
    if i=a then some (start+w/2)
    else packedCenter i rest (start+w) (n-w)

theorem packed_cover (e : Fin c) (items : List (Fin m)) (distinct : items.Nodup)
    (start n x : Nat) (H : n≤(items.map capacity).sum)
    (inside : start+n≤G.len e) (A : start≤x) (B : x<start+n) :
    ∃ i∈items, ∃ y, packedCenter i items start n=some y ∧
      Ball G.Edge i.val (G.site e y) (G.site e x) := by
  induction items generalizing start n with
  | nil => simp at H; omega
  | cons a rest ih =>
    let w := min n (capacity a)
    by_cases Block : x<start+w
    · refine ⟨a,by simp,start+w/2,by simp [packedCenter,w],?_⟩
      exact G.tileBall e start w a.val x (by dsimp [w]; omega)
        (min_le_right _ _) A Block
    · have N := List.nodup_cons.mp distinct
      have F : n-w≤(rest.map capacity).sum := by
        simp only [List.map_cons,List.sum_cons] at H
        dsimp [w]
        omega
      obtain ⟨i,I,y,Y,W⟩ := ih N.2 (start+w) (n-w) F
        (by dsimp [w]; omega) (by omega) (by dsimp [w]; omega)
      have ne : i≠a := fun E => N.1 (E ▸ I)
      exact ⟨i,List.mem_cons_of_mem _ I,y,by simpa [packedCenter,ne,w] using Y,W⟩

structure GeometricForm (specialHomes : Fin m → G.Home)
    (S : Finset (Fin m)) (ordinary : Fin c → Finset (Fin m)) : Prop where
  small : S.card≤h
  marks : ∀ a, G.InBalls specialHomes S (.inl a)
  contact : ∀ s∈G.specialSources specialHomes S, ∃ a, Ball G.Edge s.r s.home.loc (.inl a)
  avoids : ∀ e, Disjoint (ordinary e) S
  separate : ∀ e f, e≠f → Disjoint (ordinary e) (ordinary f)
  enough : ∀ e, G.gapLength m (G.specialSources specialHomes S) [] e≤
    ∑ i ∈ ordinary e, capacity i

theorem cover_fits_to_legal (default : G.Vertex) (newCenter : Fin m → G.Vertex)
    (H : ∀ v, ∃ i, Ball G.Edge i.val (newCenter i) v) :
    ∃ t≤m, ∃ s, Legal G.Edge t s ∧ ∀ v, Burned G.Edge t s v := by
  let plan : Nat → G.Vertex := fun i =>
    if R : m-i-1<m then newCenter ⟨m-i-1,R⟩ else default
  apply legal_of_cover plan
  intro v
  obtain ⟨i,I⟩ := H v
  have r := i.isLt
  refine ⟨m-i.val-1,by omega,?_⟩
  have Q : m-(m-i.val-1)-1=i.val := by omega
  simpa [plan,Q,r] using I

theorem geometric_form_legal (default : G.Vertex) (B : Fin m → G.Home) (S : Finset (Fin m))
    (O : Fin c → Finset (Fin m)) (F : G.GeometricForm B S O) :
    ∃ t≤m, ∃ s, Legal G.Edge t s ∧ ∀ v, Burned G.Edge t s v := by
  classical
  let ss := G.specialSources B S
  let a (e : Fin c) := G.gapStart m ss [] e
  let n (e : Fin c) := G.gapLength m ss [] e
  let newCenter (i : Fin m) : G.Vertex :=
    if i∈S then (B i).loc else
    if H : ∃ e, i∈O e then
      let e := H.choose
      match packedCenter i (O e).toList (a e) (n e) with
      | none => default
      | some y => G.site e y
    else default
  have preserved {i : Fin m} (I : i∈S) : newCenter i=(B i).loc := by simp [newCenter,I]
  have gives {i : Fin m} {e : Fin c} (I : i∈O e) {y : Nat}
      (Y : packedCenter i (O e).toList (a e) (n e)=some y) :
      newCenter i=G.site e y := by
    have N : i∉S := fun J => (Finset.disjoint_left.mp (F.avoids e)) I J
    have H : ∃ f, i∈O f := ⟨e,I⟩
    have C : H.choose=e := by
      by_contra Ne
      exact (Finset.disjoint_left.mp (F.separate H.choose e Ne)) H.choose_spec I
    simp [newCenter,N,H,C,Y]
  apply G.cover_fits_to_legal default newCenter
  rintro (v | ⟨e,j⟩)
  · obtain ⟨i,I,W⟩ := F.marks v
    exact ⟨i,(preserved I).symm ▸ W⟩
  · rw [← G.site_inner e j]
    by_cases H : G.InBalls B S (G.site e (j.val+1))
    · obtain ⟨i,I,W⟩ := H
      exact ⟨i,(preserved I).symm ▸ W⟩
    have X := j.isLt
    have N : G.uncovered ss e (j.val+1) :=
      ⟨by omega,by omega,fun Q => H ((G.source_cover_iff B S _).mp Q)⟩
    have C := (G.uncovered_exact m (G.specialSources_ready B S) F.contact [] e (j.val+1)).mp N
    change a e≤j.val+1 ∧ j.val+1<a e+n e at C
    have spanBound : a e+n e≤G.len e := by
      have posLen : 0<n e := by omega
      unfold a n gapStart gapLength at *
      omega
    have enough : n e≤((O e).toList.map capacity).sum := by
      simpa [n,ss,Finset.sum_toList] using F.enough e
    obtain ⟨i,I,y,Y,W⟩ := G.packed_cover e (O e).toList (Finset.nodup_toList _)
      (a e) (n e) (j.val+1) enough spanBound C.1 C.2
    exact ⟨i,(gives (Finset.mem_toList.mp I) Y).symm ▸ W⟩

theorem geometric_normal_form_iff (default : G.Vertex) :
    (∃ t≤m, ∃ s, Legal G.Edge t s ∧ ∀ v, Burned G.Edge t s v) ↔
    ∃ (B : Fin m → G.Home) (S : Finset (Fin m)) (O : Fin c → Finset (Fin m)),
      G.GeometricForm B S O := by
  constructor
  · rintro ⟨t,T,s,L,V⟩
    obtain ⟨B,J,C,M,K,A,D,E⟩ := G.legal_has_normal_form default T L V
    exact ⟨B,specials J,G.ordinary B (specials J),⟨C,M,K,A,D,E⟩⟩
  · rintro ⟨B,S,O,H⟩
    exact G.geometric_form_legal default B S O H

#print axioms packed_cover
#print axioms geometric_normal_form_iff
end BurningVerified.Corridors
