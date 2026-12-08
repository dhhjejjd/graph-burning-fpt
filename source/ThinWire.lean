import ThinStage

namespace BurningVerified.Named
open Lean Symbolic

def thinFireText (raw model : String) (limit : ℕ) : Except String Json :=
  match readRawText raw with
  | .error e => .error e
  | .ok A =>
    match Compact.IO.parseCertText model with
    | .error e => .error e
    | .ok M =>
      match A.fireThinStaged M limit with
      | .error e => .error e
      | .ok ns => .ok (namesJson ns)

theorem thinFireText_sound (raw model : String) (limit : ℕ) {J : Json}
    (H : thinFireText raw model limit=.ok J) :
    ∃ A M ss, readRawText raw=.ok A ∧ Compact.IO.parseCertText model=.ok M ∧
      (parseNames J >>= A.readNames)=.ok ss ∧ ss.length≤A.m ∧
      Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  unfold thinFireText at H
  split at H
  · contradiction
  · rename_i A R
    split at H
    · contradiction
    · rename_i M P
      split at H
      · contradiction
      · rename_i ns X
        obtain rfl := Except.ok.inj H
        have S : A.fireThin M limit=.ok ns := (A.fireThinStaged_eq M limit).symm.trans X
        obtain ⟨ss,E,V⟩ := (A.checkNames_exact ns).mp (A.fireThin_valid M limit ns S)
        refine ⟨A,M,ss,R,P,?_,V⟩
        rw [parseNames_namesJson]
        exact E

def thinExportText (raw : String) : Except String (List Numbered) :=
  (readRawText raw).map RawInput.thinMatricesStaged

theorem thinExportText_iff (raw : String) (A : RawInput) (xs : List Numbered)
    (H : readRawText raw=.ok A) (X : thinExportText raw=.ok xs) :
    (∃ (j : ℕ) (vals : List ℤ), ∃ F,xs[j]?=some F ∧ check F vals=true) ↔
      ∃ t≤A.m, ∃ ss, Legal A.edge t ss ∧ ∀ v, Burned A.edge t ss v := by
  have P : A.thinMatrices=xs := by
    simpa [thinExportText,H,Except.map,RawInput.thinMatricesStaged_eq] using X
  rw [← P]
  exact A.thin_matrices_iff.symm

#print axioms thinFireText_sound
#print axioms thinExportText_iff
end BurningVerified.Named
