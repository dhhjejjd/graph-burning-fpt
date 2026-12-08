import TreeTransport
namespace BurningVerified.Symbolic.Refute.Transport

def demoC (_ : ℕ) : List (Term ℕ) := [(0,1),(1,1)]
def demoOrigin (x : ℕ) : ℤ := if x=0 then 2 else 3

def negativeCutRows : List Row := [⟨[(0,2)],-1⟩,⟨[(0,-2)],1⟩]
def negativeCutProof : Proof :=
  .cut [(0,1)] 2 (.cut [(2,1)] 2 (.close [(0,1),(1,1)]))

def pointRows : List Row :=
  [⟨[(0,1),(0,1)],1⟩,lowerRow 0 1,upperRow 0 1]

def pointProof : Proof := .point 0 [⟨1,1,2⟩]

def demoLift (src : List Row) : List Row := ⟨[],0⟩::src.map (lift demoC demoOrigin)

theorem matchDemo (src : List Row) :
    Matching demoC demoOrigin (fun i=>i+1) src (demoLift src) := by
  intro i a I
  exact ⟨lift demoC demoOrigin a,by simp [demoLift,List.getElem?_map,I],⟨rfl,fun _=>rfl⟩⟩

theorem demoChecked (src : List Row) (p : Proof) (P : checkTree 1 src p=true) :
    ∃ q,transportProof demoC demoOrigin src (fun i=>i+1) p=some q ∧
      checkTree 2 (demoLift src) q=true := by
  apply transportProof_checked 1 2 demoC demoOrigin _ src (demoLift src) _ (matchDemo src) p P
  intro j J t T
  simp only [demoC,List.mem_cons,List.not_mem_nil,or_false] at T
  rcases T with rfl|rfl <;> decide

example : checkTree 1 negativeCutRows negativeCutProof=true := rfl
example : checkTree 1 pointRows pointProof=true := rfl
example : ∃ q, transportProof demoC demoOrigin negativeCutRows (fun i=>i+1) negativeCutProof=some q ∧
    checkTree 2 (demoLift negativeCutRows) q=true := demoChecked _ _ rfl
example : ∃ q, transportProof demoC demoOrigin pointRows (fun i=>i+1) pointProof=some q ∧
    checkTree 2 (demoLift pointRows) q=true := demoChecked _ _ rfl
end BurningVerified.Symbolic.Refute.Transport
