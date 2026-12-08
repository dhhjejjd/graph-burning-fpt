import FastBandExec

open BurningVerified.CapacityList

#eval fastFixed (m:=0) ∅ [0,0]
#eval fastFixed (m:=1) {0} [1]
#eval fastFixed (m:=4) ∅ [1,4,7]
#eval fastFixed (m:=10^40) {0} [1,tinyLimit 4 1+16,tinyLimit 4 1+17,
  10^80-4-(tinyLimit 4 1+16)-(tinyLimit 4 1+17)]
#eval fastFixed (m:=10^40) {0} [1,tinyLimit 4 1+16,tinyLimit 4 1+17,
  10^80-3-(tinyLimit 4 1+16)-(tinyLimit 4 1+17)]
