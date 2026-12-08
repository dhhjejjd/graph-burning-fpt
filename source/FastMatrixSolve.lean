import FastMatrixSeeds
set_option maxHeartbeats 1500000

namespace BurningVerified.Symbolic.FastMatrix
open HistoryIO FastRecovery
variable {h c : ℕ} {G : Corridors (Fin h) (Fin c)}

def solveTagged (m : ℕ) : List (Tagged G) → Decided G
  | [] => .inr []
  | C::cs =>
    match caseAnswer m (C.forget G) with
    | .model xs => .inl (C,xs)
    | .refutation p =>
      match solveTagged m cs with
      | .inl V => .inl V
      | .inr ps => .inr (p::ps)

theorem traverse_visit_exact (m : ℕ) (cs : List (Tagged G)) :
    traverse (visitTagged m) cs=solveTagged m cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [traverse,ih,solveTagged]
    cases E : caseAnswer m (c.forget G) with
    | model xs => simp [visitTagged,chain,E]
    | refutation ps => cases solveTagged m cs <;> simp [visitTagged,chain,E]

theorem solveStream_list (P : GraphInput) :
    solveStream P.net P.m=solveTagged P.m (tagged P.net P.m) :=
  (solveStream_exact P.net P.m).trans (traverse_visit_exact _ _)

def Solved (m : ℕ) (cs : List (Tagged G)) : Decided G → Prop
  | .inl (C,xs) => C∈cs ∧ check (boxMatrix m (C.forget G)) xs=true
  | .inr ps => Refute.scan (boxMatrix m) (cs.map (Tagged.forget G)) ps=true

theorem solveTagged_valid (m : ℕ) (cs : List (Tagged G)) :
    Solved m cs (solveTagged m cs) := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    have A := caseAnswer_valid m (C.forget G)
    cases E : caseAnswer m (C.forget G) with
    | model xs =>
      rw [E] at A
      simp only [solveTagged,E,Solved]
      exact ⟨by simp,A⟩
    | refutation p =>
      rw [E] at A
      cases S : solveTagged m cs with
      | inl a =>
        obtain ⟨D,xs⟩ := a
        rw [S] at ih
        exact (by simpa [solveTagged,E,S,Solved] using
          (show (D=C ∨ D∈cs) ∧ check (boxMatrix m (D.forget G)) xs=true from
            ⟨Or.inr ih.1,ih.2⟩))
      | inr ps =>
        rw [S] at ih
        have Ck : Refute.checkNumbered (boxMatrix m (C.forget G)) p=true := by
          simp only [Refute.checkNumbered,Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr (fun r R => List.all_eq_true.mpr
            (fun t T => decide_eq_true (boxMatrix_scoped _ r R t T))),A⟩
        simp [solveTagged,E,S,Solved,Refute.scan,Ck,show
          Refute.scan (boxMatrix m) (cs.map (Tagged.forget G)) ps=true from ih]

def solveProjectedMatrix (P : GraphInput) : Except String (RunModelPlan P ⊕ List Refute.Proof) :=
  match solveStream P.net P.m with
  | .inr ps => .ok (.inr ps)
  | .inl (C,xs) => do
    let ss ← ReplayJson.fromOpt "invalid coordinates in branch model" (projectModel P.net C xs)
    let W ← prepareFast P ss
    pure (.inl W)

theorem solveProjectedMatrix_total (P : GraphInput) :
    ∃ ans,solveProjectedMatrix P=.ok ans ∧
      match ans with
      | .inl W => ∃ ss, prepareFast P ss=.ok W
      | .inr ps => refute P.net P.m ps=true := by
  have V := solveTagged_valid P.m (tagged P.net P.m)
  unfold solveProjectedMatrix
  rw [solveStream_list]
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

def solveProjected (P : GraphInput) : Except String (RunModelPlan P ⊕ List Refute.Proof) :=
  match trySeed P with
  | some (_,W) => .ok (.inl W)
  | none => solveProjectedMatrix P

theorem solveProjected_total (P : GraphInput) :
    ∃ ans,solveProjected P=.ok ans ∧
      match ans with
      | .inl W => ∃ ss,prepareFast P ss=.ok W
      | .inr ps => refute P.net P.m ps=true := by
  cases E : trySeed P with
  | none => simpa only [solveProjected,E] using solveProjectedMatrix_total P
  | some V =>
    obtain ⟨ss,W⟩ := V
    exact ⟨.inl W,by simp [solveProjected,E],ss,trySeed_ok P ss W E⟩

#print axioms solveProjected_total
end BurningVerified.Symbolic.FastMatrix

namespace BurningVerified.Named
open Lean Symbolic FastMatrix HistoryIO FastRecovery

def probeFast (A : RawInput) : Except String (Json ⊕ List Refute.Proof) :=
  if H : 0<A.names.size then do
    let C := A.compress H
    match ← solveProjected C.compact with
    | .inl W => pure (.inl (writeRawRun C W))
    | .inr ps => pure (.inr ps)
  else .ok (.inl Json.null)

def ProbeOK (A : RawInput) : (Json ⊕ List Refute.Proof) → Prop
  | .inl J => if H : 0<A.names.size then ∃ W, checkRawRun (A.compress H) J=.ok W
               else J=Json.null
  | .inr ps => fastRefute A A.m ps=true

theorem probeFast_total (A : RawInput) : ∃ ans,probeFast A=.ok ans ∧ ProbeOK A ans := by
  by_cases H : 0<A.names.size
  · let C := A.compress H
    obtain ⟨ans,E,V⟩ := solveProjected_total C.compact
    cases ans with
    | inl W =>
      obtain ⟨ss,K⟩ := V
      have P := prepareFast_wire C.compact K
      have X : (writeRawRun C W).getObjVal? "compression"=.ok (compressionJson C) := rfl
      have Y : (writeRawRun C W).getObjVal? "plan"=.ok (writeRunDoc W) := rfl
      refine ⟨.inl (writeRawRun C W),?_,?_⟩
      · simp [probeFast,H,C,E,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp only [ProbeOK,dif_pos H]
        exact ⟨W,by change checkRawRun C (writeRawRun C W)=.ok W; simp [checkRawRun,X,Y,P]⟩
    | inr ps =>
      exact ⟨.inr ps,by simp [probeFast,H,C,E,Bind.bind,Except.bind,Pure.pure,Except.pure],
        by simp only [ProbeOK,fastRefute,dif_pos H]; exact V⟩
  · exact ⟨.inl Json.null,by simp [probeFast,H],by simp [ProbeOK,H]⟩

theorem probeFast_sound (A : RawInput) {ans : Json ⊕ List Refute.Proof}
    (R : probeFast A=.ok ans) : ProbeOK A ans := by
  obtain ⟨b,B,P⟩ := probeFast_total A
  cases B.symm.trans R
  exact P

theorem probeFast_decision (A : RawInput) :
    (∃ J, probeFast A=.ok (.inl J)) ↔ burns A A.m := by
  have W (J : Json) (V : ProbeOK A (.inl J)) : burns A A.m := by
    by_cases H : 0<A.names.size
    · obtain ⟨Q,C⟩ := (show ∃ Q,checkRawRun (A.compress H) J=.ok Q from
        by simpa only [ProbeOK,dif_pos H] using V)
      exact checkRawRun_sound _ _ Q C
    · have E : A.names.size=0 := by omega
      exact ⟨0,Nat.zero_le _,[],Legal.empty,fun v => Fin.elim0 (Fin.cast E v)⟩
  constructor
  · rintro ⟨J,R⟩
    exact W J (probeFast_sound A R)
  · intro B
    obtain ⟨R,E,V⟩ := probeFast_total A
    cases R with
    | inl J => exact ⟨J,E⟩
    | inr ps => exact (fastRefute_sound A A.m ps V B).elim

#print axioms probeFast_total
#print axioms probeFast_decision
end BurningVerified.Named
