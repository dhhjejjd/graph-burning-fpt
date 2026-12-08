import StreamOptimize
open Lean
set_option maxHeartbeats 2000000

namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar Refute.Spatial

theorem stream_suffix_inert {α β : Type*} (visit : α→β ⊕ List Proof) (p q : List α)
    (w : β) (H : traverse visit p=.inl w) :
    traverse visit (p++q)=.inl w := by
  rw [traverse_append,H]
  rfl

theorem nativeFor_total (A : Numbered) (W : wellScoped A.width A.rows)
    (B : BoundedRelaxation A) (N : A.width=2 ∨ A.width=3) :
    ∃ r,nativeFor A=some r := by
  obtain ⟨w,rs⟩ := A
  change w=2 ∨ w=3 at N
  rcases N with rfl|rfl
  · obtain ⟨r,R,_⟩ := solvePlanar6_total rs W B
    exact ⟨r,by simpa [nativeFor] using R⟩
  · obtain ⟨r,R,_⟩ := adjustedNative6_total rs W B
    exact ⟨r,by simpa [nativeFor] using R⟩
#print axioms nativeFor_total
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named

def streamOptimizeShort (raw : String) : Except String Json := do
  let A ← readRawText raw
  let W ← streamOptimize A
  pure W.shortJson

theorem streamOptimizeShort_end_to_end (raw : String) (A : RawInput) (H : readRawText raw=.ok A) :
    ∃ W : FastOpt,streamOptimizeShort raw=.ok W.shortJson ∧ checkEitherData A W.shortJson=true ∧
      burns A W.rounds ∧ (∀ d<W.rounds,¬burns A d) ∧
      W.shortJson.compress.utf8ByteSize≤W.json.compress.utf8ByteSize := by
  obtain ⟨W,E,V⟩ := streamOptimize_certified A
  have C : W.check A=true := by simpa [checkFastOptData,readFastOpt_json] using V
  refine ⟨W,?_,by simp [checkEitherData,readEitherOpt_shortJson,C],(W.check_sound A C).1,
    (W.check_sound A C).2,shortJson_size_le W⟩
  simp [streamOptimizeShort,H,E,Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms streamOptimizeShort_end_to_end
end BurningVerified.Named
