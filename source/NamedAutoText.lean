import NamedAuto
import NamedCliIO

namespace BurningVerified.Named
open Lean HistoryIO

/-- Model recovery for a raw input file. An empty graph needs neither
    compression nor an integer model. -/
def modelFromText (raw model : String) (limit : ℕ) : Except String (List String) :=
  match readRawText raw with
  | .error msg => .error msg
  | .ok A =>
    if H : 0<A.names.size then
      match Symbolic.Compact.IO.parseCertText model with
      | .error msg => .error msg
      | .ok M => (A.compress H).modelHistory M limit
    else .ok []

theorem modelFromText_accepted (raw model : String) (limit : ℕ) (ns : List String)
    (R : modelFromText raw model limit=.ok ns) :
    ∃ A, readRawText raw=.ok A ∧ A.checkNames ns=true := by
  unfold modelFromText at R
  split at R
  · contradiction
  · rename_i A Q
    refine ⟨A,Q,?_⟩
    split at R
    · rename_i H
      split at R
      · contradiction
      · exact A.compress_names_valid H _ limit ns R
    · rename_i N
      injection R with J
      subst ns
      have Z : A.names.size=0 := by omega
      exact checkEmpty_sound A (by simp [checkEmpty,Array.isEmpty,Z])

theorem modelFromText_sound (raw model : String) (limit : ℕ) (ns : List String)
    (R : modelFromText raw model limit=.ok ns) :
    ∃ A ss, readRawText raw=.ok A ∧ (parseNames (namesJson ns) >>= A.readNames)=.ok ss ∧
      ss.length≤A.m ∧ Legal A.edge ss.length (HistoryEngine.stamp 0 [] ss) ∧
      ∀ v, Burned A.edge ss.length (HistoryEngine.stamp 0 [] ss) v := by
  obtain ⟨A,Q,V⟩ := modelFromText_accepted raw model limit ns R
  obtain ⟨ss,Z,H⟩ := (A.checkNames_exact ns).mp V
  refine ⟨A,ss,Q,?_,H⟩
  rw [parseNames_namesJson]
  exact Z

theorem modelFromText_nonempty_exact (raw model : String) (A : RawInput)
    (M : ModelCert) (limit : ℕ) (P : readRawText raw=.ok A)
    (Q : Symbolic.Compact.IO.parseCertText model=.ok M) (H : 0<A.names.size) :
    (∃ ns, modelFromText raw model limit=.ok ns) ↔
      let C := A.compress H
      C.compact.net.numberVertices≤limit ∧
        ∃ D, Symbolic.Compact.decode C.compact.net A.m M.branch M.values=some D ∧
          (D.1.cut=C.compact.c ∨ A.m≤limit) := by
  simp only [modelFromText,P,Q,dif_pos H]
  exact (A.compress H).modelHistory_exact M limit

#print axioms modelFromText_sound
#print axioms modelFromText_nonempty_exact
end BurningVerified.Named
