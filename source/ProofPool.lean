import CertifiedOptimize6
open Lean
set_option maxHeartbeats 2300000

namespace BurningVerified.Symbolic.Refute
deriving instance DecidableEq for Pin
deriving instance DecidableEq for Proof

def proofPool (ps : List Proof) : List Proof := ps.eraseDups

def proofRefs (ps : List Proof) : List Nat := ps.map (fun p=>(proofPool ps).idxOf p)

def unpackPool (pool : Array Proof) (refs : List Nat) : Except String (List Proof) :=
  refs.mapM (fun i=>ReplayJson.fromOpt "proof reference out of range" pool[i]?)

theorem pool_roundtrip_aux (ps pool : List Proof) (I : ∀ p∈ps,p∈pool) :
    unpackPool pool.toArray (ps.map (fun p=>pool.idxOf p))=.ok ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have P := List.getElem?_idxOf (I p (by simp))
    have E : ReplayJson.fromOpt "proof reference out of range" pool.toArray[pool.idxOf p]?=.ok p := by
      rw [List.getElem?_toArray,P]
      rfl
    have R := ih (fun p P=>I p (List.mem_cons_of_mem _ P))
    simp only [unpackPool,List.map_cons,List.mapM_cons,E,show
      List.mapM (fun i => ReplayJson.fromOpt "proof reference out of range" pool.toArray[i]?)
        (ps.map (fun p => pool.idxOf p)) = _ from R]
    rfl

theorem pool_roundtrip (ps : List Proof) :
    unpackPool (proofPool ps).toArray (proofRefs ps)=.ok ps :=
  pool_roundtrip_aux ps _ (fun _p P=>List.mem_eraseDups.mpr P)

theorem unpack_length (pool : Array Proof) (rs : List Nat) (ps : List Proof)
    (H : unpackPool pool rs=.ok ps) : ps.length=rs.length := by
  induction rs generalizing ps with
  | nil =>
    have E : []=ps := Option.some.inj (congrArg Except.toOption H)
    subst ps
    rfl
  | cons i ids ih =>
    unfold unpackPool at H
    simp only [List.mapM_cons] at H
    cases E : pool[i]? with
    | none => simp [ReplayJson.fromOpt,E,Bind.bind,Except.bind] at H
    | some p =>
      change (do let q ← ReplayJson.fromOpt "proof reference out of range" pool[i]?
                 let qs ← unpackPool pool ids
                 pure (q::qs)) = .ok ps at H
      rw [E] at H
      cases R : unpackPool pool ids with
      | error e => simp [ReplayJson.fromOpt,R,Bind.bind,Except.bind] at H
      | ok qs =>
        have S : p::qs=ps := by
          simpa [ReplayJson.fromOpt,R,Bind.bind,Except.bind,Pure.pure,Except.pure] using H
        subst ps
        simp [ih _ R]

-- Reused proof bytes are not a permission to cache verification across rows.
theorem same_proof_different_context :
    checkTree 1 [⟨[], -1⟩] (.close [(0,1)]) = true ∧
    checkTree 1 [⟨[], 0⟩] (.close [(0,1)]) = false := by decide

#print axioms pool_roundtrip
#print axioms unpack_length
#print axioms same_proof_different_context
end BurningVerified.Symbolic.Refute
