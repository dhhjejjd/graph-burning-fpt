import RefuteCodec

namespace BurningVerified.Named
open Lean HistoryEngine

noncomputable def RawInput.burningNumber (A : RawInput) : ℕ :=
  sInf {k : ℕ | burns A k}

theorem burningNumber_standard (A : RawInput) (H : 0<A.names.size) :
    A.burningNumber = sInf {k | StandardCover A.simpleGraph k} := by
  unfold RawInput.burningNumber
  congr 1
  ext k
  exact legal_iff_standard A.simpleGraph ⟨0,H⟩ k

theorem burningNumber_at (A : RawInput) (ss : List (Fin A.names.size))
    (L : Legal A.edge ss.length (stamp 0 [] ss))
    (C : ∀ v, Burned A.edge ss.length (stamp 0 [] ss) v)
    (N : ∀ k<ss.length, ¬burns A k) : ss.length=A.burningNumber := by
  apply le_antisymm
  · by_contra! Q
    have V : burns A A.burningNumber :=
      Nat.sInf_mem (show {k : ℕ | burns A k}.Nonempty from ⟨A.names.size,burns_card A⟩)
    exact N _ Q V
  · exact Nat.sInf_le (show burns A ss.length from ⟨_,le_refl _,_,L,C⟩)

theorem optimize_exact_number (A : RawInput) :
    ∃ J ns ps ss, optimizeJson A=.ok J ∧ checkOptimalData A J=true ∧
      parseOptimalData J=.ok (ns,ps) ∧ A.readNames ns=.ok ss ∧ ss.length=A.burningNumber := by
  obtain ⟨J,R,F⟩ := optimizeJson_certified A
  obtain ⟨ns,ps,ss,P,T,L,C,N⟩ := checkOptimalData_sound A J F
  exact ⟨J,ns,ps,ss,R,F,P,T,burningNumber_at A ss L C N⟩

#print axioms burningNumber_at
#print axioms optimize_exact_number
end BurningVerified.Named
