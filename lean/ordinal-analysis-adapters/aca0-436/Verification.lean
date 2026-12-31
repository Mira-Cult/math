import OrdinalAnalysisAdaptersACA0436
open L2Logic.ACA0 L2Logic.L2 OrdinalAnalysisAdaptersACA0436.Certificates
#eval Certificate.check noExtraCheck (.ax (.eqRefl .zero)) (.eq .zero .zero)
#eval Certificate.check noExtraCheck (.ax (.eqRefl .zero)) Form.bot
#print axioms checkerExact
#print axioms materializationSound
#print axioms materializationComplete
#print axioms semanticSoundness
#print axioms hostReification
