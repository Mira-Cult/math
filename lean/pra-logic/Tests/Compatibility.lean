import PRALogic
open Aperture.PRA Aperture.PRA.Object

#print axioms sound
#print axioms complete
#print axioms characterization
#print axioms discharge
#print axioms hilbert

example (A : Theory) (Γ : List Fm) (p : Fm) : Derives A Γ (.imp p p) :=
  (hilbert A Γ).imp_id p

example (A : Theory) (Γ : List Fm) (p : Fm) : Derives A Γ (.imp p p.neg.neg) :=
  (hilbert A Γ).dni p
#print axioms Protocol.checked
#print axioms Protocol.observed
#print axioms addAssoc
