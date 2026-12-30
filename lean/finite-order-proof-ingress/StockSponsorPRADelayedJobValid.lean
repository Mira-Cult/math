import StockSponsorPRADelayedPending

/-!
**Search terms** · recursive delivery | induction matrix | signed numerical obligations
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

def Roots (D n H : M) :=
  Keeps D H ∧ memM (sPosM (inv (ePM O n))) H = O ∧
  memM (sPosM (step (ePM O n))) H = O ∧ memM (sPosM (eApM (ePM O n) eZeroM)) H = O

theorem Roots.keep {H K : M} (h : Roots D n H) (k : Keeps H K) : Roots D n K :=
  ⟨h.1.trans k,k.mem h.2.1,k.mem h.2.2.1,k.mem h.2.2.2⟩

def Start (D n : M) (Q : M → Prop) (p H T : M) :=
  Q p → Roots D n H → Pending p H → Delivers H (view p eZeroM) (result (start p H)) T
def Advance (D n : M) (Q : M → Prop) (p v H T : M) :=
  Q p → Roots D n H → Numeric.Safe Z v → memM (sPosM (view p v)) H = O →
    Delivers H (view p (eSuccM v)) (result (advance p v H)) T
def Work (D n : M) (P Q : M → Prop) (t p H T : M) :=
  P t → Q p → Roots D n H → Pending p H → Delivers H (view p (fieldM t 1)) (result (work t p H)) T

def Valid (D n : M) (P Q : M → Prop) (x : M) :=
  let j := F x
  let T := G x
  let a := F (G j)
  let b := G (G j)
  (F j = Z → Start D n Q a b T) ∧
  (F j = O → Advance D n Q a (F b) (G b) T) ∧
  (F j = lit 2 → Work D n P Q a (F b) (G b) T)

def measure (x : M) := at1 height (F x)
omit [Model M] in
theorem measure_term : Term (measure (M:=M)) := by unfold measure F; pra_matrix

omit [Model M] in
theorem rootsQF (D n : M) : QF (Roots D n) := by
  unfold Roots Keeps StockModelOrderedCat.size LEq memM run
  pra_matrix

theorem deliversQF (ha : Term a) (hb : Term b) (hc : Term c) (hd : Term d) :
    QF (fun x => Delivers (a x) (b x) (c x) (d x)) := by
  have h : QF (fun y : M => Delivers (F y) (F (G y)) (F (G (G y))) (G (G (G y)))) := by
    unfold Delivers Keeps StockModelOrderedCat.size LEq run memM sPosM node1M consN
      complete foldrM treeCheckM F G pairN tri
    pra_matrix
  simpa only [fstPair,sndPair] using qfAt h (pairTerm ha (pairTerm hb (pairTerm hc hd)))

theorem validQF (D n : M) (hp : QF P) (hq : QF Q) : QF (Valid D n P Q) := by
  have mem : QF (fun x : M => memM (sPosM (F x)) (G x) = O) := by
    unfold memM sPosM node1M consN pairN tri F G
    pra_matrix
  have fa : Term (fun x : M => F (G (F x))) := by unfold F G; pra_matrix
  have gb : Term (fun x : M => G (G (F x))) := by unfold F G; pra_matrix
  have fb : Term (fun x : M => F (G (G (F x)))) := by unfold F G; pra_matrix
  have gc : Term (fun x : M => G (G (G (F x)))) := by unfold F G; pra_matrix
  have gt : Term (G (M:=M)) := by unfold G; pra_matrix
  have ff (k : M) : QF (fun x : M => F (F x) = k) := by unfold F; pra_matrix
  have safe : QF (fun x : M => Numeric.Safe Z x) := by unfold Numeric.Safe wfEM closedEM; pra_matrix
  have hit := qfAt mem (pairTerm (viewTerm fa fb) gc)
  simp only [fstPair,sndPair] at hit
  have sv : Term (fun x : M => eSuccM x) := by unfold eSuccM node1M consN pairN tri; pra_matrix
  have val : Term (fun x : M => fieldM x 1) := by unfold fieldM; pra_matrix
  refine QF.conj ((ff Z).imp ((qfAt hq fa).imp ((qfAt (rootsQF D n) gb).imp
    ((pendingQF fa gb).imp (deliversQF gb (viewTerm fa (.par eZeroM)) (resultTerm ?_) gt))))) (.conj
    ((ff O).imp ((qfAt hq fa).imp ((qfAt (rootsQF D n) gc).imp ((qfAt safe fb).imp
      (hit.imp (deliversQF gc (viewTerm fa (termAt sv fb)) (resultTerm ?_) gt))))))
    ((ff (lit 2)).imp ((qfAt hp fa).imp ((qfAt hq fb).imp ((qfAt (rootsQF D n) gc).imp
      ((pendingQF fb gc).imp (deliversQF gc (viewTerm fb (termAt (a:=fun y => fieldM y 1) val fa)) (resultTerm ?_) gt)))))))
  · exact pairTerm (.par Z) (pairTerm fa gb)
  · exact pairTerm (.par O) (pairTerm fa (pairTerm fb gc))
  · exact pairTerm (.par (lit 2)) (pairTerm fa (pairTerm fb gc))

#print axioms validQF
end StockSponsor.PRA.Delayed.Linked
