import FastRunOutputSize

open BurningBand BurningVerified.CapacityList BurningVerified.FastRecovery
open BurningOrdinary.Batch

#eval (witness (10^40) 2 4 {0,2} (profileOf [1,4])).map
  (fun (fee,F) => (fee, List.ofFn (fun i => holesList (F i))))
#eval (witness 1 1 1 {0} (profileOf [1])).isNone
#eval (witness 0 0 0 ∅ (profileOf [0,0])).isSome
#eval (mediumBin {0,1,2,5,6} 128).map holesList
#eval (mediumBin {0,1,2,5,6} 129).map holesList
