module

public import Ideal

@[expose] public section

#synth BorelSpace (ℕ → Bool)
#print TallIdeal.Law
#print TallIdeal.Tall
#print TallIdeal.codes
#print TallIdeal.decode
#print TallIdeal.Ramsey
#check TallIdeal.noTallAnalyticRamsey
#check TallIdeal.noTallBorelRamsey
#print axioms TallIdeal.noTallAnalyticRamsey
#print axioms TallIdeal.noTallBorelRamsey

#print TallIdeal.Pairs
#print TallIdeal.PairRamsey
#check TallIdeal.noTallBorelPairRamsey
#print axioms TallIdeal.noTallBorelPairRamsey
#print axioms TallIdeal.pairRamsey_iff
#print axioms TallIdeal.tower_exists
#print axioms TallIdeal.positivePath
#print axioms TallIdeal.factB
#print axioms TallIdeal.baireMeasurableSet_projection
#print axioms TallIdeal.State.transitions
#print axioms TallIdeal.State.path_small
