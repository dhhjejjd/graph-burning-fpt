import FastRunOrder
import ThinColumns

namespace BurningVerified.FastRecovery
open BurningOrdinary.Batch BurningVerified.Corridors BurningVerified.HistoryIO
open BurningVerified.Symbolic BurningVerified.CapacityList

variable {h c : ℕ} (G : Corridors (Fin h) (Fin c))

def tagDemand (f : Fin c→ℕ) : Labeled (Fin c) := (longIds G).map fun e => (e,f e)

def byKey (keys : List (Fin c)) (rows : List (List Run)) (e : Fin c) : List Run :=
  (rows[keys.idxOf e]?).getD []

def recoverRows (m : ℕ) (S : RSet m) (f : Fin c→ℕ) : Option (Fin c→List Run) :=
  (recoverLabeled m S (tagDemand G f)).map fun (keys,rs) => byKey keys rs

structure RealRows (m : ℕ) (H : Finset ℕ) (f : Fin c→ℕ) (R : Fin c→List Run) : Prop where
  ready : ∀ e r,r∈expandRuns (R e) → r<m ∧ r∉H
  separate : ∀ e z r,r∈expandRuns (R e) → r∈expandRuns (R z) → e=z
  distinct : ∀ e,(expandRuns (R e)).Nodup
  enough : ∀ e,f e≤runMass (R e)
  positive : ∀ e r,r∈R e → r.lo<r.hi
  short : ∀ e,G.len e≤1 → R e=[]

private theorem byKey_nil {keys : List (Fin c)} {rows : List (List Run)}
    (L : rows.length=keys.length) {e} (N : e∉keys) : byKey keys rows e=[] := by
  have B : ¬keys.idxOf e < rows.length := by
    rw [L]
    exact mt List.idxOf_lt_length_iff.mp N
  rw [byKey,getElem?_neg rows (keys.idxOf e) B]
  rfl

private theorem key_row {keys : List (Fin c)} {rows : List (List Run)}
    (L : rows.length=keys.length) {e} (E : e∈keys) :
    ∃ j, ∃ (J : j<keys.length), ∃ (J' : j<rows.length),
      keys[j]=e ∧ byKey keys rows e=rows[j] := by
  have J := List.idxOf_lt_length_iff.mpr E
  exact ⟨keys.idxOf e,J,by omega,List.getElem_idxOf J,by simp [byKey,getElem?_pos,show keys.idxOf e<rows.length by omega]⟩

theorem ledger_byKey {m : ℕ} {H : Finset ℕ} {f : Fin c→ℕ} {keys : Labeled (Fin c)}
    {rows : List (List Run)} (P : keys.Perm (tagDemand G f))
    (V : Ledger H m (amounts keys) rows) (Z : ∀ e,G.len e≤1 → f e=0) :
    RealRows G m H f (byKey (keys.map Prod.fst) rows) := by
  let K := keys.map Prod.fst
  have L : rows.length=K.length := by simpa [K,amounts] using V.quotas.length_eq.symm
  have On (e : Fin c) : e∈K ↔ 1<G.len e := by
    have T := (P.map Prod.fst).mem_iff (a:=e)
    simpa [K,tagDemand,List.map_map,Function.comp_def,mem_longIds] using T
  have Pos (e : Fin c) (E : e∈K) :
      ∃ j, ∃ (J : j<keys.length), ∃ (J' : j<rows.length), keys[j].1=e ∧ keys[j].2=f e ∧
        byKey K rows e=rows[j] := by
    obtain ⟨j,J,J',B,C⟩ := key_row L E
    have J0 : j<keys.length := by simpa [K] using J
    have Q : keys[j]∈tagDemand G f := P.mem_iff.mp (List.getElem_mem J0)
    obtain ⟨u,_,U⟩ := List.mem_map.mp Q
    have A : keys[j].1=e := by simpa only [K,List.getElem_map] using B
    have W : f u=keys[j].2 := congrArg Prod.snd U
    have Ue : u=e := (congrArg Prod.fst U).trans A
    exact ⟨j,J0,J',A,by rw [Ue] at W; exact W.symm,C⟩
  have Short (e : Fin c) (E : G.len e≤1) : byKey K rows e=[] :=
    byKey_nil L (fun J => (Nat.not_lt_of_ge E) ((On e).mp J))
  have Membership (e : Fin c) (r : ℕ) (A : r∈expandRuns (byKey K rows e)) :
      ∃ j, ∃ (J : j<keys.length), ∃ (J' : j<rows.length), keys[j].1=e ∧ r∈expandRuns rows[j] := by
    by_cases E : e∈K
    · obtain ⟨j,J,J',B,_,C⟩ := Pos e E
      exact ⟨j,J,J',B,C ▸ A⟩
    · have N : byKey (keys.map Prod.fst) rows e=[] := byKey_nil L E
      rw [N] at A; simp [expandRuns] at A
  have All : (rows.map expandRuns).flatten.Nodup := V.distinct
  refine ⟨?_,?_,?_,?_,?_,Short⟩
  · intro e r E
    obtain ⟨j,_,J,_,A⟩ := Membership e r E
    exact V.fresh _ (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨rows[j],List.getElem_mem J,rfl⟩,A⟩)
  · intro e z r E F
    obtain ⟨j,J,J',A,B⟩ := Membership e r E
    obtain ⟨k,K0,K',C,D⟩ := Membership z r F
    have Pair := (List.nodup_flatten.mp All).2
    have Q (x y : ℕ) (X : x<rows.length) (Y : y<rows.length) (XY : x<y) :
        List.Disjoint (expandRuns rows[x]) (expandRuns rows[y]) := by
      have T := List.pairwise_iff_getElem.mp Pair x y
        (by simpa using X) (by simpa using Y) XY
      simpa only [List.getElem_map] using T
    rcases lt_trichotomy j k with L|L|L
    · exact (Q j k J' K' L B D).elim
    · subst k; exact A.symm.trans C
    · exact (Q k j K' J' L D B).elim
  · intro e
    by_cases E : e∈K
    · obtain ⟨j,_,J,_,_,A⟩ := Pos e E
      rw [A]
      exact (List.nodup_flatten.mp All).1 _ (List.mem_map_of_mem (List.getElem_mem J))
    · have N : byKey (keys.map Prod.fst) rows e=[] := byKey_nil L E
      rw [N]; simp [expandRuns]
  · intro e
    by_cases E : e∈K
    · obtain ⟨j,J,J',_,C,A⟩ := Pos e E
      have Q := V.quotas.get (i:=j) (by simpa [amounts] using J) J'
      rw [A,← C]
      simpa only [List.get_eq_getElem,amounts,List.getElem_map] using Q
    · have small : G.len e≤1 := Nat.le_of_not_gt (fun D => E ((On e).mpr D))
      simp only [Z e small,Nat.zero_le]
  · intro e r R
    by_cases E : e∈K
    · obtain ⟨j,_,J,_,_,A⟩ := Pos e E
      rw [A] at R
      exact V.positive _ (List.getElem_mem J) _ R
    · have N : byKey (keys.map Prod.fst) rows e=[] := byKey_nil L E
      rw [N] at R
      simp at R

theorem recoverRows_build {m} (S : RSet m) (f : Fin c→ℕ) (A : Fit S (amounts (tagDemand G f)))
    (Z : ∀ e,G.len e≤1 → f e=0) :
    ∃ R, recoverRows G m S f=some R ∧ RealRows G m (asNat S) f R := by
  obtain ⟨ks,rs,P,V,E⟩ := recoverLabeled_build S (tagDemand G f) A
  exact ⟨_,by simp [recoverRows,E],ledger_byKey G P V Z⟩

#print axioms ledger_byKey
#print axioms recoverRows_build
end BurningVerified.FastRecovery
