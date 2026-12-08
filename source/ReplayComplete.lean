import ReplayCheck
import ExactSpan

namespace BurningVerified.Corridors
variable {h c : Nat} (G : Corridors (Fin h) (Fin c))

/-- Numeric shape test, with no graph-coverage premise hidden in it. -/
def tileFormat (m : Nat) (e : Fin c) : List (Chunk (Fin c)) → Nat → Nat → Prop
  | [], _, n => n=0
  | ⟨f,a,b,s,form⟩::tail, start, n =>
    f=e ∧ s=start ∧ a≤b ∧ b<m ∧
      match form with
      | some len => a=b ∧ 0<len ∧ len≤2*a+1 ∧ start+len≤G.len e ∧ len≤n ∧
          tileFormat m e tail (start+len) (n-len)
      | none =>
        let w := runWidth a (b+1-a)
        start+w≤G.len e ∧ w≤n ∧ tileFormat m e tail (start+w) (n-w)

theorem checkTiles_complete (m : Nat) (e : Fin c) (ss : List (Source G))
    (blocks : List (Chunk (Fin c))) (selected : List {r // r∈blocks}) (start n : Nat)
    (H : G.tileFormat m e (selected.map Subtype.val) start n) :
    (G.checkTiles m e ss blocks selected start n).isSome=true := by
  induction selected generalizing start n with
  | nil =>
    have N : n=0 := H
    subst n
    simp [checkTiles]
  | cons row tail ih =>
    rcases row with ⟨⟨f,a,b,s,form⟩,mem⟩
    simp only [List.map_cons,tileFormat] at H
    obtain ⟨Ef,Es,R,M,F⟩ := H
    subst f
    subst s
    cases form with
    | none =>
      let w := runWidth a (b+1-a)
      obtain ⟨A,B,T⟩ : start+w≤G.len e ∧ w≤n ∧
        G.tileFormat m e (tail.map Subtype.val) (start+w) (n-w) := F
      have I := ih (start+w) (n-w) T
      have P : ∃ out, G.checkTiles m e ss blocks tail (start+w) (n-w)=some out := by
        cases E : G.checkTiles m e ss blocks tail (start+w) (n-w) with
        | none => simp [E] at I
        | some out => exact ⟨out,rfl⟩
      obtain ⟨out,E⟩ := P
      rw [checkTiles]
      simp [R,M,A,B,E,w] at *
    | some len =>
      obtain ⟨equal,P,Q,K,J,T⟩ := F
      subst b
      have I := ih (start+len) (n-len) T
      obtain ⟨out,E⟩ : ∃ out, G.checkTiles m e ss blocks tail (start+len) (n-len)=some out := by
        cases A : G.checkTiles m e ss blocks tail (start+len) (n-len) with
        | none => simp [A] at I
        | some out => exact ⟨out,rfl⟩
      rw [checkTiles]
      simp [P,Q,K,J,E,M]

theorem markCert_complete (m : Nat) (ss : List (Source G)) (blocks : List (Chunk (Fin c)))
    (a : Fin h) (ready : ∀ s∈ss,s.r<m)
    (covered : ∃ s∈ss, Ball G.Edge s.r s.home.loc (.inl a)) :
    (G.markCert G.solved m ss blocks a).isSome=true := by
  obtain ⟨s,H,W⟩ := covered
  obtain ⟨p,P,Q⟩ := (G.computed_shortest s.home a s.r).mp W
  cases E : G.markCert G.solved m ss blocks a with
  | some out => rfl
  | none =>
    unfold markCert at E
    have F := List.findSome?_eq_none_iff.mp E
    have U := F ⟨s,H⟩ (by simp)
    have V : s.r<m ∧ p.cost≤s.r := ⟨ready _ H,Q⟩
    simp [P,V] at U

theorem checkPath_complete (m : Nat) (ss : List (Source G)) (blocks : List (Chunk (Fin c)))
    (e : Fin c)
    (T : let l := (G.span G.solved m ss blocks e false).w
         let r := (G.span G.solved m ss blocks e true).w
         G.tileFormat m e (((blocks.attach.filter (fun q => q.val.e==e)).map Subtype.val))
           (l+1) (G.len e-1-l-r)) :
    (G.checkPath G.solved m ss blocks e).isSome=true := by
  let l := (G.span G.solved m ss blocks e false).w
  let r := (G.span G.solved m ss blocks e true).w
  let xs := blocks.attach.filter (fun q => q.val.e==e)
  have I := G.checkTiles_complete m e ss blocks xs (l+1) (G.len e-1-l-r) T
  obtain ⟨out,E⟩ : ∃ out, G.checkTiles m e ss blocks xs (l+1) (G.len e-1-l-r)=some out := by
    cases V : G.checkTiles m e ss blocks xs (l+1) (G.len e-1-l-r) with
    | none => simp [V] at I
    | some out => exact ⟨out,rfl⟩
  unfold checkPath
  change (do
    let tile ← G.checkTiles m e ss blocks xs (l+1) (G.len e-1-l-r)
    pure (⟨_,_,tile.proof⟩ : G.PathResult m (G.records ss blocks) e)).isSome=true
  simp [E]

theorem allFin_complete {n : Nat} {F : Fin n → Type} (get : (i : Fin n) → Option (F i))
    (H : ∀ i, (get i).isSome=true) : (allFin get).isSome=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have J := H 0
    have K := ih (fun i => get i.succ) (fun i => H i.succ)
    cases A : get 0 with
    | none => simp [A] at J
    | some a =>
      cases B : allFin (fun i => get i.succ) with
      | none => simp [B] at K
      | some b =>
        change ((get 0).bind (fun head =>
          (allFin (fun i => get i.succ)).bind (fun tail =>
            some (fun i : Fin (n+1) => Fin.cases (motive:=F) head tail i)))).isSome=true
        simp [A,B]

/-- Completeness for the numeric format at the exact gap length, with marker
    coverage checked in the unit-edge graph, not stipulated as successful code. -/
theorem verify_complete (m : Nat) (ss : List (Source G)) (blocks : List (Chunk (Fin c)))
    (ready : ∀ s∈ss,s.r<m) (order : G.ByRadius (G.records ss blocks))
    (marks : ∀ v, ∃ s∈ss, Ball G.Edge s.r s.home.loc (.inl v))
    (tile : ∀ e,
      let l := (G.span G.solved m ss blocks e false).w
      let r := (G.span G.solved m ss blocks e true).w
      G.tileFormat m e ((blocks.attach.filter (fun q => q.val.e==e)).map Subtype.val)
        (l+1) (G.len e-1-l-r)) :
    (ReplayInput.verify G m ss blocks).isSome=true := by
  let A := allFin (fun a => G.markCert G.solved m ss blocks a)
  let B := allFin (fun e => G.checkPath G.solved m ss blocks e)
  have MA := allFin_complete _ (fun a => G.markCert_complete m ss blocks a ready (marks a))
  have MB := allFin_complete _ (fun e => G.checkPath_complete m ss blocks e (tile e))
  obtain ⟨av,E⟩ : ∃ av,A=some av := by
    cases H : A with
    | none => change A.isSome=true at MA; simp [H] at MA
    | some av => exact ⟨av,rfl⟩
  obtain ⟨bv,F⟩ : ∃ bv,B=some bv := by
    cases H : B with
    | none => change B.isSome=true at MB; simp [H] at MB
    | some bv => exact ⟨bv,rfl⟩
  unfold ReplayInput.verify
  simp only [show allFin (fun a => G.markCert G.solved m ss blocks a)=some av from E,
    show allFin (fun e => G.checkPath G.solved m ss blocks e)=some bv from F]
  simp [order]

#print axioms verify_complete
end BurningVerified.Corridors
