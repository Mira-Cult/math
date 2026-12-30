import StockSponsorPRADelayedJobNeed

/-!
**Search terms** · numerical induction | recursive job parameters | saved continuation selection
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section

def Ticket (D n : M) (P Q : M → Prop) (k y : M) :=
  measure y <ₚ k → Valid D n P Q y

theorem ticket {k j : M} : Ticket D n P Q k (pairN j T) ↔ Need D n P Q k j T := by
  unfold Ticket measure Need
  rw [fstPair]

def afterMove (j p x y d T : M) :=
  pairN j (complete (move p x y d (G (result j))) T)

def addBase (p H T : M) :=
  let q := fieldM p 4
  let t := fieldM p 3
  let a := fieldM t 1
  afterMove (work t q H) q a (eAddM a eZeroM) (lnSymM (lnAddZM a)) T
def mulBase (p H T : M) :=
  let q := fieldM p 4
  let a := fieldM (fieldM p 3) 1
  afterMove (start q H) q eZeroM (eMulM a eZeroM) (lnSymM (lnMulZM a)) T
def addNext (q a v H T : M) :=
  afterMove (advance q (eAddM a v) H) q (eSuccM (eAddM a v)) (eAddM a (eSuccM v))
    (lnSymM (lnAddSM a v)) T
def mulNext (p v H T : M) :=
  let q := fieldM p 4
  let t := fieldM p 3
  let a := fieldM t 1
  afterMove (work t (hold (eMulM a v) q) H) q (eAddM (eMulM a v) a)
    (eMulM a (eSuccM v)) (lnSymM (lnMulSM a v)) T

omit [Model M] in
theorem secondTerm (h : Term a) : Term (fun x => G (a x)) :=
  termAt (a:=G) (by unfold G; pra_matrix) h
omit [Model M] in
theorem wordTerm (i : Nat) (h : Term a) : Term (fun x => fieldM (a x) i) :=
  termAt (a:=fun y => fieldM y i) (by unfold fieldM; pra_matrix) h

theorem binaryTerm (f : M → M → M) (hf : Term (fun y => f (F y) (G y)))
    (ha : Term a) (hb : Term b) : Term (fun x => f (a x) (b x)) := by
  have h := termAt hf (pairTerm ha hb)
  simp only [fstPair,sndPair] at h
  exact h

theorem startTerm (ha : Term a) (hb : Term b) : Term (fun x => start (a x) (b x)) :=
  pairTerm (.par Z) (pairTerm ha hb)
theorem advanceTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => advance (a x) (b x) (c x)) := pairTerm (.par O) (pairTerm ha (pairTerm hb hc))
theorem workTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => work (a x) (b x) (c x)) := pairTerm (.par (lit 2)) (pairTerm ha (pairTerm hb hc))

theorem afterTerm {f : M → M} (ha : Term a) (hb : Term b) (hc : Term c)
    (hd : Term d) (he : Term e) (hf : Term f) :
    Term (fun x => afterMove (a x) (b x) (c x) (d x) (e x) (f x)) :=
  pairTerm ha (completeTerm (moveTerm hb hc hd he (secondTerm (resultTerm ha))) hf)

theorem addTerm (ha : Term a) (hb : Term b) :
    Term (fun x => eAddM (a x) (b x)) :=
  binaryTerm eAddM (by unfold eAddM node2M consN pairN tri F G; pra_matrix) ha hb

theorem lineAddTerm (ha : Term a) (hb : Term b) :
    Term (fun x => lnSymM (lnAddSM (a x) (b x))) :=
  binaryTerm (fun y z => lnSymM (lnAddSM y z))
    (by unfold lnSymM lnAddSM node1M node2M consN pairN tri F G; pra_matrix) ha hb

omit [Model M] in
theorem baseAddTerm (ha : Term a) : Term (fun x => lnSymM (lnAddZM (a x))) :=
  termAt (a:=fun y => lnSymM (lnAddZM y))
    (by unfold lnSymM lnAddZM node1M consN pairN tri; pra_matrix) ha

theorem mulTerm (ha : Term a) (hb : Term b) :
    Term (fun x => eMulM (a x) (b x)) :=
  binaryTerm eMulM (by unfold eMulM node2M consN pairN tri F G; pra_matrix) ha hb

theorem lineMulTerm (ha : Term a) (hb : Term b) :
    Term (fun x => lnSymM (lnMulSM (a x) (b x))) :=
  binaryTerm (fun y z => lnSymM (lnMulSM y z))
    (by unfold lnSymM lnMulSM node1M node2M consN pairN tri F G; pra_matrix) ha hb

omit [Model M] in
theorem baseMulTerm (ha : Term a) : Term (fun x => lnSymM (lnMulZM (a x))) :=
  termAt (a:=fun y => lnSymM (lnMulZM y))
    (by unfold lnSymM lnMulZM node1M consN pairN tri; pra_matrix) ha

omit [Model M] in
theorem succTerm (ha : Term a) : Term (fun x => eSuccM (a x)) :=
  termAt (a:=eSuccM) (by unfold eSuccM node1M consN pairN tri; pra_matrix) ha

theorem holdTerm (ha : Term a) (hb : Term b) :
    Term (fun x => hold (a x) (b x)) :=
  binaryTerm hold (by unfold hold fieldM node4M consN pairN tri F G; pra_matrix) ha hb

theorem layerTerm (i : Nat) (ha : Term a) (hb : Term b) :
    Term (fun x => layer i (a x) (b x)) :=
  binaryTerm (layer i) (by unfold layer fieldM node4M consN pairN tri F G; pra_matrix) ha hb

theorem addBaseTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => addBase (a x) (b x) (c x)) :=
  afterTerm (workTerm (wordTerm 3 ha) (wordTerm 4 ha) hb) (wordTerm 4 ha)
    (wordTerm 1 (wordTerm 3 ha)) (addTerm (wordTerm 1 (wordTerm 3 ha)) (.par eZeroM))
    (baseAddTerm (wordTerm 1 (wordTerm 3 ha))) hc

theorem mulBaseTerm (ha : Term a) (hb : Term b) (hc : Term c) :
    Term (fun x => mulBase (a x) (b x) (c x)) :=
  afterTerm (startTerm (wordTerm 4 ha) hb) (wordTerm 4 ha)
    (.par eZeroM) (mulTerm (wordTerm 1 (wordTerm 3 ha)) (.par eZeroM))
    (baseMulTerm (wordTerm 1 (wordTerm 3 ha))) hc

theorem addNextTerm (ha : Term a) (hb : Term b) (hc : Term c) (hd : Term d) (he : Term e) :
    Term (fun x => addNext (a x) (b x) (c x) (d x) (e x)) :=
  afterTerm (advanceTerm ha (addTerm hb hc) hd) ha (succTerm (addTerm hb hc))
    (addTerm hb (succTerm hc)) (lineAddTerm hb hc) he

theorem mulNextTerm (ha : Term a) (hb : Term b) (hc : Term c) (hd : Term d) :
    Term (fun x => mulNext (a x) (b x) (c x) (d x)) := by
  have v := wordTerm 1 (wordTerm 3 ha)
  exact afterTerm (workTerm (wordTerm 3 ha) (holdTerm (mulTerm v hb) (wordTerm 4 ha)) hc)
    (wordTerm 4 ha) (addTerm (mulTerm v hb) v) (mulTerm v (succTerm hb)) (lineMulTerm v hb) hd

#print axioms addNextTerm
#print axioms mulNextTerm
end
end StockSponsor.PRA.Delayed.Linked
