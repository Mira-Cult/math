import PALogic.DerivationBuilders
import PALogic.Soundness

open PALogic.Spec.PA
open PALogic.PAControls

#check_failure PALogic.Spec.Machine
#check_failure PALogic.Spec.beepAtForm
#check_failure PALogic.PATrace.finiteBeta

theorem identity (p : Form) : Derives (.imp p p) := imp_id p
theorem additionZero (t : Term) : Derives (.eq (.add t .zero) t) := Derives.pa3 t

#check PALogic.pa_sound
#check PALogic.pa_consistent
#check PosForm.sigma1_complete
#print axioms identity
#print axioms PALogic.pa_sound
#print axioms PALogic.pa_consistent
#print axioms PosForm.sigma1_complete
