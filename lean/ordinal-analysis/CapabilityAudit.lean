import OrdinalAnalysis

set_option autoImplicit false
set_option warningAsError true

open OrdinalAnalysis

#print axioms Capability.Justification.RelativeWellFoundedness.ofObjectImplication
#print axioms Capability.Justification.ObjectRelativeWF.toHost
#print axioms Capability.Justification.ObjectWF.toHost
#print axioms Capability.Justification.BaseImplication.transfer
#print axioms WellFoundedSpec.ofObjectProof
#print axioms Capability.Notation.OrderIsomorphism.inverseExact
#print axioms Capability.Calibration.RankRecursion.unique
#print axioms Capability.Notation.OrderIsomorphism.pullbackRank
#print axioms Capability.Notation.OrderIsomorphism.exactRanks
#print axioms WellFoundedSpec.ofIsomorphism
#print axioms Capability.Reduction.AllLegalFamily.accessible
#print axioms Capability.Reduction.ResourceReduction.terminates
#print axioms Capability.Derivation.UniformProofFamily.existsProof
#print axioms Capability.Realization.RawArithmeticDecision.toArithmeticDecision
#print axioms Capability.Realization.RawArithmeticDecision.rejectIllegal
#print axioms Capability.Realization.RawArithmeticDecision.rejectMalformedPair
#print axioms Capability.Realization.RawFunctionRealization.readback
#print axioms Capability.Strategy.StrategyOptimality.agree
#print axioms HigherOperator.relativePreservation
#print axioms Capability.Justification.ObjectDilatorPreservation.toHost
#print axioms boundedListingCalibration
#print axioms constantCalibration
#print axioms ceilingNotAttained
#print axioms Examples.omegaSequence
#print axioms Examples.identityDilator
#print axioms Examples.identityHigher_preserves
#print axioms Examples.rawSuccessor_invalid
#print axioms Examples.rawSuccessor_valid
#print axioms Examples.countdownAll

#check Registry.ProfileEntry
#check Capability.Calibration.RestrictionBenchmark
#check Capability.Notation.NotationOperation
#check Capability.Operator.HigherFiniteSupport
#check Capability.Realization.NumericProofFamily
