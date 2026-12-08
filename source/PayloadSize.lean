import SmallFarkas
import ActiveChartHeight
import ProofIndices
set_option maxHeartbeats 5100000
namespace BurningVerified.Symbolic.Refute.Transport

structure PayloadCaps where
  terms : ℕ
  coeff : ℕ
  uses : ℕ
  mult : ℕ
  level : ℕ

def PayloadCaps.holds (C : PayloadCaps) (p : Proof) :=
  PurePayload C.terms C.coeff C.uses C.mult C.level p

theorem purePayload_mono {p : Proof} {a b c d e A B C D E : ℕ}
    (H : PurePayload a b c d e p)
    (K₁ : a≤A) (K₂ : b≤B) (K₃ : c≤C) (K₄ : d≤D) (K₅ : e≤E) :
    PurePayload A B C D E p := by
  induction p with
  | close us =>
    exact ⟨H.1.trans K₃,fun u U=>(H.2 u U).trans K₄⟩
  | point bad pins => exact H.elim
  | cut us div p ih => exact H.elim
  | split ts k l r il ir =>
    obtain ⟨a,b,c,d,e⟩ := H
    exact ⟨a.trans K₁,fun t T=>(b t T).trans K₂,c.trans K₅,il d,ir e⟩

def integerFields : Proof→ℕ
  | .close us => 1+2*us.length
  | .split ts _ l r => 2+2*ts.length+integerFields l+integerFields r
  | .cut us _ p => 2+2*us.length+integerFields p
  | .point _ pins => 2+3*pins.length

def localFields (C : PayloadCaps) := max (1+2*C.uses) (2+2*C.terms)

theorem integerFields_bound (C : PayloadCaps) (p : Proof) (H : C.holds p) :
    integerFields p≤(proofShape p).nodes*localFields C := by
  induction p with
  | close us =>
    have T : us.length≤C.uses := H.1
    change 1+2*us.length≤1*localFields C
    have Q : 1+2*us.length≤1+2*C.uses := by omega
    simpa only [one_mul,localFields] using Q.trans (le_max_left _ _)
  | point bad pins => exact H.elim
  | cut us div p ih => exact H.elim
  | split ts k l r il ir =>
    obtain ⟨A,_,_,L,R⟩ := H
    have T : 2+2*ts.length≤2+2*C.terms := by omega
    have K : 2+2*ts.length≤localFields C := T.trans (le_max_right (1+2*C.uses) _)
    have Y := il L
    have Z := ir R
    simp only [proofShape,Shape.nodes,integerFields,Nat.add_mul,one_mul]
    omega

def smallSupportOracle (h : ℕ) (support : Numbered→Option (List ℕ)) (A : Numbered) : Option (List Use) := do
  let idx ← support A
  let us ← reconstructSupport A (fun i : Fin idx.length=>idx.get i)
  if us.all (fun u=>decide (u.2≤2^(farkasHeight A.width h))) then some us else none

theorem smallSupportOracle_checked (h : ℕ) (support : Numbered→Option (List ℕ)) (A : Numbered)
    (us : List Use) (P : smallSupportOracle h support A=some us) :
    checkNumbered A (.close us)=true ∧ us.length≤A.width+1 ∧
      ∀ u∈us,u.2≤2^(farkasHeight A.width h) := by
  unfold smallSupportOracle at P
  obtain ⟨idx,_,P⟩ := Option.bind_eq_some_iff.mp P
  obtain ⟨v,V,P⟩ := Option.bind_eq_some_iff.mp P
  split at P
  · rename_i W
    cases P
    have H := reconstructSupport_sound A _ _ V
    exact ⟨H.1,H.2,fun u U=>of_decide_eq_true (List.all_eq_true.mp W u U)⟩
  · contradiction

#print axioms integerFields_bound
#print axioms smallSupportOracle_checked
end BurningVerified.Symbolic.Refute.Transport
