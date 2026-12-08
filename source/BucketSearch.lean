import BucketIndex

namespace BurningVerified.Volume

structure ProbeOps (n : ℕ) (σ : Type) where
  lookup : CompactKey n → σ → Bool × ℕ × ℕ
  store : CompactKey n → σ → σ

structure ProbeRun (σ β : Type) where
  answer : Option β
  nodes : ℕ
  cache : σ
  queries : ℕ
  setTests : ℕ
  candidateTests : ℕ

def ProbeRun.Rel {σ τ β : Type} (D : σ→τ→Prop) (r : ProbeRun σ β) (s : ProbeRun τ β) : Prop :=
  r.answer=s.answer ∧ r.nodes=s.nodes ∧ D r.cache s.cache ∧
    r.queries=s.queries ∧ r.setTests=s.setTests ∧ r.candidateTests≤s.candidateTests

def probeScan {σ α β : Type} (f : α→σ→ProbeRun σ β) : List α→σ→ProbeRun σ β
  | [],C => ⟨none,0,C,0,0,0⟩
  | a::as,C =>
    let R := f a C
    match R.answer with
    | some _ => R
    | none =>
      let S := probeScan f as R.cache
      ⟨S.answer,R.nodes+S.nodes,S.cache,R.queries+S.queries,R.setTests+S.setTests,R.candidateTests+S.candidateTests⟩

theorem probeScan_rel {σ τ α β : Type}
    (D : σ→τ→Prop) (f : α→σ→ProbeRun σ β) (g : α→τ→ProbeRun τ β)
    (xs : List α) (B : σ) (C : τ) (H : D B C)
    (P : ∀ a∈xs,∀ X Y,D X Y→ProbeRun.Rel D (f a X) (g a Y)) :
    ProbeRun.Rel D (probeScan f xs B) (probeScan g xs C) := by
  induction xs generalizing B C with
  | nil => exact ⟨rfl,rfl,H,rfl,rfl,le_rfl⟩
  | cons a as I =>
    have A := P a (by simp) B C H
    obtain ⟨E,N,K,Q,T,V⟩ := A
    cases F : (g a C).answer with
    | some x =>
      simp only [probeScan,F,E.trans F]
      exact ⟨E,N,K,Q,T,V⟩
    | none =>
      have ⟨E',N',K',Q',T',V'⟩ := I (f a B).cache (g a C).cache K
        (fun b M => P b (by simp [M]))
      simp only [probeScan,F,E.trans F]
      exact ⟨E',congrArg₂ Nat.add N N',K',congrArg₂ Nat.add Q Q',congrArg₂ Nat.add T T',Nat.add_le_add V V'⟩

def probeSearch {n : ℕ} {σ : Type} (A : ProbeOps n σ) (cut : ResidualCut n) :
    List (TaggedRow n)→ℕ→Finset (Fin n)→σ→ProbeRun σ (List (Fin n))
  | [],_,U,C => ⟨if U=∅ then some [] else none,1,C,0,0,0⟩
  | row::rows,d,U,C =>
    let p := A.lookup (d,U) C
    if p.1 then ⟨none,1,C,1,p.2.1,p.2.2⟩
    else if cut (row::rows) U then ⟨none,1,A.store (d,U) C,1,p.2.1,p.2.2⟩
    else
      let S := probeScan (fun a D =>
        let R := probeSearch A cut rows (d-1) (U\a.2) D
        {R with answer := R.answer.map (a.1::·)}) row C
      ⟨S.answer,1+S.nodes,if S.answer.isNone then A.store (d,U) S.cache else S.cache,
        1+S.queries,p.2.1+S.setTests,p.2.2+S.candidateTests⟩

theorem probeSearch_rel {n k : ℕ} {σ τ : Type} (D : σ→τ→Prop)
    (f : ProbeOps n σ) (g : ProbeOps n τ)
    (look : ∀ key X Y,D X Y→
      (f.lookup key X).1=(g.lookup key Y).1 ∧ (f.lookup key X).2.1=(g.lookup key Y).2.1 ∧
      (f.lookup key X).2.2≤(g.lookup key Y).2.2)
    (store : ∀ (key : CompactKey n) X Y,key.1≤k→D X Y→D (f.store key X) (g.store key Y))
    (cut : ResidualCut n) (rows : List (TaggedRow n)) (d : ℕ) (F : d≤k)
    (U : Finset (Fin n)) (B : σ) (C : τ) (H : D B C) :
    ProbeRun.Rel D (probeSearch f cut rows d U B) (probeSearch g cut rows d U C) := by
  induction rows generalizing d U B C with
  | nil => exact ⟨rfl,rfl,H,rfl,rfl,le_rfl⟩
  | cons row rows I =>
    have ⟨J,Jset,Jcand⟩ := look (d,U) B C H
    by_cases L : (g.lookup (d,U) C).1=true
    · simp only [probeSearch,J,Jset,if_pos L]
      exact ⟨rfl,rfl,H,rfl,rfl,Jcand⟩
    · by_cases E : cut (row::rows) U=true
      · simp only [probeSearch,J,Jset,if_neg L,if_pos E]
        exact ⟨rfl,rfl,store (d,U) B C F H,rfl,rfl,Jcand⟩
      · simp only [probeSearch,J,Jset,if_neg L,if_neg E]
        let u := fun (a : Fin n × Finset (Fin n)) X =>
          let R := probeSearch f cut rows (d-1) (U\a.2) X
          {R with answer := R.answer.map (a.1::·)}
        let v := fun (a : Fin n × Finset (Fin n)) Y =>
          let R := probeSearch g cut rows (d-1) (U\a.2) Y
          {R with answer := R.answer.map (a.1::·)}
        have ⟨T,N,K,Q,W,Y⟩ := probeScan_rel D u v row B C H (fun a _ X Y M => by
          have ⟨T,N,K,Q,W,Y⟩ := I (d-1) (by omega) (U\a.2) X Y M
          exact ⟨congrArg (Option.map (a.1::·)) T,N,K,Q,W,Y⟩)
        change ProbeRun.Rel D
          ⟨(probeScan u row B).answer,1+(probeScan u row B).nodes,
            if (probeScan u row B).answer.isNone then f.store (d,U) (probeScan u row B).cache else (probeScan u row B).cache,
            1+(probeScan u row B).queries,(g.lookup (d,U) C).2.1+(probeScan u row B).setTests,
            (f.lookup (d,U) B).2.2+(probeScan u row B).candidateTests⟩
          ⟨(probeScan v row C).answer,1+(probeScan v row C).nodes,
            if (probeScan v row C).answer.isNone then g.store (d,U) (probeScan v row C).cache else (probeScan v row C).cache,
            1+(probeScan v row C).queries,(g.lookup (d,U) C).2.1+(probeScan v row C).setTests,
            (g.lookup (d,U) C).2.2+(probeScan v row C).candidateTests⟩
        refine ⟨T,congrArg (1+·) N,?_,congrArg (1+·) Q,congrArg ((g.lookup (d,U) C).2.1+·) W,Nat.add_le_add Jcand Y⟩
        rw [T]
        split
        · exact store (d,U) _ _ F K
        · exact K

def flatProbeOps {n : ℕ} (cap : ℕ) : ProbeOps n (CompactCache n) :=
  ⟨fun key C => let p := lookupProbe key C; (p.1,p.2.2,p.2.1),storeCompact cap⟩

def bucketProbeOps {n : ℕ} (cap : ℕ) : ProbeOps n (DepthBucket n) :=
  ⟨fun key C => let p := C.probe key; (p.1,p.2,p.2),DepthBucket.place cap⟩

def bucketRoot {n : ℕ} (cut : ResidualCut n) (cap : ℕ) (rows : List (TaggedRow n))
    (U : Finset (Fin n)) : ProbeRun (DepthBucket n) (List (Fin n)) :=
  probeSearch (bucketProbeOps cap) cut rows rows.length U (DepthBucket.empty n rows.length)

theorem bucketRoot_exact {n : ℕ} (cut : ResidualCut n) (cap : ℕ) (rows : List (TaggedRow n))
    (U : Finset (Fin n)) :
    ProbeRun.Rel (BucketRep rows.length) (bucketRoot cut cap rows U)
      (probeSearch (flatProbeOps cap) cut rows rows.length U []) :=
  probeSearch_rel (BucketRep rows.length) (bucketProbeOps cap) (flatProbeOps cap)
    (fun key B C H => by
      have E := H.probe key
      change (B.probe key).1=(localProbe key C).1 ∧
        (B.probe key).2=(localProbe key C).2 ∧
        (B.probe key).2≤(lookupProbe key C).2.1
      exact ⟨congrArg Prod.fst E,congrArg Prod.snd E,
        (Nat.le_of_eq (congrArg Prod.snd E)).trans (lookupProbe_valid key C).2.1⟩) (fun key _ _ E H => H.place cap key E)
    cut rows rows.length le_rfl U _ [] (BucketRep.empty n rows.length)

#print axioms probeSearch_rel
#print axioms bucketRoot_exact
end BurningVerified.Volume
