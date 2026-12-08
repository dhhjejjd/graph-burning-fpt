import BandSchedule

open BurningBand BurningVerified.CapacityList

def twoHoles : Finset (Fin (10^40)) := {0,2}

#eval solve (10^40) 2 4 {0,2} (profileOf [1,4])
#eval solve 1 1 1 {0} (profileOf [1])
#eval solve 0 0 0 ∅ (profileOf [])
#eval packingDP twoHoles [0]
#eval packingDP twoHoles [1,10^60,10^80-10^60-9]
#eval packingDP twoHoles [1,10^60,10^80-10^60-8]
