import StreamWith
set_option maxHeartbeats 3200000
namespace BurningVerified.Symbolic.FastMatrix
open Refute Refute.Transport Refute.Planar Refute.Spatial
open HistoryIO FastRecovery
variable {h c : ℕ} {G : Corridors (Fin h) (Fin c)}

def nativeFor (A : Numbered) : Option Planar.Answer :=
  if A.width=3 then adjustedNative6 A.rows
  else if A.width=2 then solvePlanar6 A else none

theorem nativeFor_checked (A : Numbered) (r : Planar.Answer) (E : nativeFor A=some r) :
    match r with
    | .inl xs => check A xs=true
    | .inr p => checkNumbered A p=true := by
  obtain ⟨w,rs⟩ := A
  change (if w=3 then _ else if w=2 then _ else _)=some r at E
  split at E
  · rename_i H
    subst w
    have K := adjustedNative6_checked _ _ E
    cases r with
    | inl xs => exact K
    | inr p => exact K.1
  · split at E
    · rename_i H
      subst w
      have K := solvePlanar6_checked _ _ E
      cases r with
      | inl xs => exact K
      | inr p => exact K.1
    · contradiction

def caseNative (m : ℕ) (s : System G) : Refute.Answer :=
  match nativeFor (boxMatrix m s) with
  | some (.inl xs) => .model xs
  | some (.inr p) => .refutation p
  | none => caseAnswer m s

theorem caseNative_valid (m : ℕ) (s : System G) :
    (caseNative m s).valid (boxMatrix m s).width (boxMatrix m s).rows := by
  unfold caseNative
  split
  · rename_i xs E
    exact nativeFor_checked _ (.inl xs) E
  · rename_i p E
    have R := nativeFor_checked _ (.inr p) E
    simp only [checkNumbered,Bool.and_eq_true] at R
    exact R.2
  · exact caseAnswer_valid m s

def visitNative (m : ℕ) (C : Tagged G) : Decided G :=
  match caseNative m (C.forget G) with
  | .model xs => .inl (C,xs)
  | .refutation p => .inr [p]

def streamNative (G : Corridors (Fin h) (Fin c)) (m : ℕ) : Decided G :=
  streamWith G m (visitNative m)

def solveTaggedNative (m : ℕ) : List (Tagged G) → Decided G
  | [] => .inr []
  | C::cs =>
    match caseNative m (C.forget G) with
    | .model xs => .inl (C,xs)
    | .refutation p =>
      match solveTaggedNative m cs with
      | .inl V => .inl V
      | .inr ps => .inr (p::ps)

theorem traverse_native_exact (m : ℕ) (cs : List (Tagged G)) :
    traverse (visitNative m) cs=solveTaggedNative m cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [traverse,ih,solveTaggedNative]
    cases E : caseNative m (c.forget G) with
    | model xs => simp [visitNative,chain,E]
    | refutation ps => cases solveTaggedNative m cs <;> simp [visitNative,chain,E]

theorem streamNative_list (P : GraphInput) :
    streamNative P.net P.m=solveTaggedNative P.m (tagged P.net P.m) :=
  (streamWith_exact P.net P.m (visitNative P.m)).trans (traverse_native_exact _ _)

theorem solveTaggedNative_valid (m : ℕ) (cs : List (Tagged G)) :
    Solved m cs (solveTaggedNative m cs) := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    have A := caseNative_valid m (C.forget G)
    cases E : caseNative m (C.forget G) with
    | model xs =>
      rw [E] at A
      simp only [solveTaggedNative,E,Solved]
      exact ⟨by simp,A⟩
    | refutation p =>
      rw [E] at A
      cases S : solveTaggedNative m cs with
      | inl a =>
        obtain ⟨D,xs⟩ := a
        rw [S] at ih
        exact (by simpa [solveTaggedNative,E,S,Solved] using
          (show (D=C ∨ D∈cs) ∧ check (boxMatrix m (D.forget G)) xs=true from
            ⟨Or.inr ih.1,ih.2⟩))
      | inr ps =>
        rw [S] at ih
        have Ck : Refute.checkNumbered (boxMatrix m (C.forget G)) p=true := by
          simp only [Refute.checkNumbered,Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
            (fun t T => decide_eq_true (boxMatrix_scoped _ r R t T))),A⟩
        simp [solveTaggedNative,E,S,Solved,Refute.scan,Ck,show
          Refute.scan (boxMatrix m) (cs.map (Tagged.forget G)) ps=true from ih]

def solveProjectedNative (P : GraphInput) : Except String (RunModelPlan P ⊕ List Refute.Proof) :=
  match streamNative P.net P.m with
  | .inr ps => .ok (.inr ps)
  | .inl (C,xs) => do
    let ss ← ReplayJson.fromOpt "invalid coordinates in branch model" (projectModel P.net C xs)
    let W ← prepareFast P ss
    pure (.inl W)

theorem solveProjectedNative_total (P : GraphInput) :
    ∃ ans,solveProjectedNative P=.ok ans ∧
      match ans with
      | .inl W => ∃ ss, prepareFast P ss=.ok W
      | .inr ps => refute P.net P.m ps=true := by
  have V := solveTaggedNative_valid P.m (tagged P.net P.m)
  unfold solveProjectedNative
  rw [streamNative_list]
  split
  · rename_i ps E
    rw [E] at V
    change Refute.scan (boxMatrix P.m) ((tagged P.net P.m).map (Tagged.forget P.net)) ps=true at V
    rw [forget_tagged] at V
    exact ⟨.inr ps,rfl,V⟩
  · rename_i C xs E
    rw [E] at V
    obtain ⟨ss,W,M,K⟩ := model_plan P C xs V.1 V.2
    exact ⟨.inl W,by simp [M,K,ReplayJson.fromOpt,Bind.bind,Except.bind,Pure.pure,Except.pure],
      ss,K⟩

#print axioms solveProjectedNative_total
end BurningVerified.Symbolic.FastMatrix
