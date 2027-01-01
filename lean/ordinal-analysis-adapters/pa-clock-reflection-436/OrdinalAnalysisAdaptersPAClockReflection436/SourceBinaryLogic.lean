import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermGraph
import OrdinalAnalysisAdaptersPASchematic436.ContextProofBuilder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model (ctxLaw1 ctxLaw1Valid ctxLaw2 ctxLaw2Valid)
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Apply a literal nested source implication under a common actual
context, given proofs of both its assumption and context. -/
def ctxApplyNested (h g p r hg hp c:PR k):PR k:=
  ctxMP h p r (impChainProof h g (mkImp p r) hg c) hp
theorem ctxApplyNestedValid (h g p r hg hp c:PR k)(v:Fin k→M)
    (hH:VForm (eval h v))(hG:VForm (eval g v))(hP:VForm (eval p v))(hR:VForm (eval r v))
    (a:VProof (eval hg v) (eval (mkImp h g) v))
    (b:VProof (eval hp v) (eval (mkImp h p) v))
    (d:VProof (eval c v) (eval (mkImp g (mkImp p r)) v)):
    VProof (eval (ctxApplyNested h g p r hg hp c) v) (eval (mkImp h r) v):=
  ctxMPValid _ _ _ _ _ v hH hP hR (impChainValid _ _ _ _ _ v hH hG (validImp _ _ v hP hR) a d) b

/-- Shared three-premise receipt-law application for conjunction and the
two disjunction branches. Constructor proof is closed; the other two
proofs are under the actual selected context. -/
def ctxThreeLaw (h A B C R ca cb cc law:PR k):PR k:=
  ctxLaw2 h A (mkAnd B C) R (weakenCode h A ca) (ctxAndProof h B C cb cc) law
theorem ctxThreeLawValid (h A B C R ca cb cc law:PR k)(v:Fin k→M)
    (hh:VForm (eval h v))(ha:VForm (eval A v))(hb:VForm (eval B v))(hc:VForm (eval C v))(hr:VForm (eval R v))
    (pa:VProof (eval ca v) (eval A v))
    (pb:VProof (eval cb v) (eval (mkImp h B) v))
    (pc:VProof (eval cc v) (eval (mkImp h C) v))
    (pl:VProof (eval law v) (eval (mkImp (mkAnd A (mkAnd B C)) R) v)):
    VProof (eval (ctxThreeLaw h A B C R ca cb cc law) v) (eval (mkImp h R) v):=
  ctxLaw2Valid _ _ _ _ _ _ _ v hh ha (andCodeValid _ _ v hb hc) hr
    (weakenValid _ _ _ v hh ha pa) (ctxAndValid _ _ _ _ _ v hh hb hc pb pc) pl

def conjoinedReceipt (g p q A B C R ca cb cc law:PR k):PR k:=
  let native:=mkAnd p q
  let h:=mkAnd g native
  let hg:=andLeftProof g native
  let hn:=andRightProof g native
  let hp:=impChainProof h native p hn (andLeftProof p q)
  let hq:=impChainProof h native q hn (andRightProof p q)
  let rb:=ctxApplyNested h g p B hg hp cb
  let rc:=ctxApplyNested h g q C hg hq cc
  curryProof g native R (ctxThreeLaw h A B C R ca rb rc law)

theorem conjoinedReceiptValid (g p q A B C R ca cb cc law:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (ha:VForm (eval A v))(hb:VForm (eval B v))(hc:VForm (eval C v))(hr:VForm (eval R v))
    (pa:VProof (eval ca v) (eval A v))
    (pb:VProof (eval cb v) (eval (mkImp g (mkImp p B)) v))
    (pc:VProof (eval cc v) (eval (mkImp g (mkImp q C)) v))
    (pl:VProof (eval law v) (eval (mkImp (mkAnd A (mkAnd B C)) R) v)):
    VProof (eval (conjoinedReceipt g p q A B C R ca cb cc law) v)
      (eval (mkImp g (mkImp (mkAnd p q) R)) v):=by
  let native:=mkAnd p q
  let h:=mkAnd g native
  have hv:=andCodeValid p q v hp hq
  have hh:=andCodeValid g native v hg hv
  have h_g:=andLeftValid g native v hg hv
  have h_n:=andRightValid g native v hg hv
  have h_p:=impChainValid h native p _ _ v hh hv hp h_n (andLeftValid p q v hp hq)
  have h_q:=impChainValid h native q _ _ v hh hv hq h_n (andRightValid p q v hp hq)
  have h_b:=ctxApplyNestedValid h g p B _ _ cb v hh hg hp hb h_g h_p pb
  have h_c:=ctxApplyNestedValid h g q C _ _ cc v hh hg hq hc h_g h_q pc
  exact curryValid g native R _ v hg hv hr (ctxThreeLawValid h A B C R _ _ _ law v hh ha hb hc hr pa h_b h_c pl)

/-- Actual disjunction elimination inside a fixed context. No hidden
choice of a true branch in the numerical proof printer. -/
def ctxOrElim (g p q R left right:PR k):PR k:=
  exchangeProof (mkOr p q) g R
    (orElimProof p q (mkImp g R) (exchangeProof g p R left) (exchangeProof g q R right))
theorem ctxOrElimValid (g p q R left right:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))(hr:VForm (eval R v))
    (hl:VProof (eval left v) (eval (mkImp g (mkImp p R)) v))
    (hh:VProof (eval right v) (eval (mkImp g (mkImp q R)) v)):
    VProof (eval (ctxOrElim g p q R left right) v) (eval (mkImp g (mkImp (mkOr p q) R)) v) := by
  have ho:=orCodeValid p q v hp hq
  have hgr:=validImp g R v hg hr
  exact exchangeValid _ _ _ _ v ho hg hr (orElimValid _ _ _ _ _ v hp hq hgr
    (exchangeValid g p R left v hg hp hr hl) (exchangeValid g q R right v hg hq hr hh))

def disjoinedReceipt (g p q A B C S T R ca cb cc sb sc leftLaw rightLaw:PR k):PR k:=
  let hl:=mkAnd g p
  let hr:=mkAnd g q
  let b:=ctxApplyNested hl g p B (andLeftProof g p) (andRightProof g p) cb
  let c:=ctxApplyNested hr g q C (andLeftProof g q) (andRightProof g q) cc
  let left:=curryProof g p R (ctxThreeLaw hl A B T R ca b (weakenCode hl T sc) leftLaw)
  let right:=curryProof g q R (ctxThreeLaw hr A S C R ca (weakenCode hr S sb) c rightLaw)
  ctxOrElim g p q R left right

theorem disjoinedReceiptValid (g p q A B C S T R ca cb cc sb sc leftLaw rightLaw:PR k)(v:Fin k→M)
    (hg:VForm (eval g v))(hp:VForm (eval p v))(hq:VForm (eval q v))
    (ha:VForm (eval A v))(hb:VForm (eval B v))(hc:VForm (eval C v))
    (hs:VForm (eval S v))(ht:VForm (eval T v))(hr:VForm (eval R v))
    (pa:VProof (eval ca v) (eval A v))
    (pb:VProof (eval cb v) (eval (mkImp g (mkImp p B)) v))
    (pc:VProof (eval cc v) (eval (mkImp g (mkImp q C)) v))
    (ps:VProof (eval sb v) (eval S v))(pt:VProof (eval sc v) (eval T v))
    (pl:VProof (eval leftLaw v) (eval (mkImp (mkAnd A (mkAnd B T)) R) v))
    (pr:VProof (eval rightLaw v) (eval (mkImp (mkAnd A (mkAnd S C)) R) v)):
    VProof (eval (disjoinedReceipt g p q A B C S T R ca cb cc sb sc leftLaw rightLaw) v)
      (eval (mkImp g (mkImp (mkOr p q) R)) v):=by
  let hl:=mkAnd g p
  let hr':=mkAnd g q
  have hlv:=andCodeValid g p v hg hp
  have hrv:=andCodeValid g q v hg hq
  have hB:=ctxApplyNestedValid hl g p B _ _ cb v hlv hg hp hb (andLeftValid g p v hg hp) (andRightValid g p v hg hp) pb
  have hC:=ctxApplyNestedValid hr' g q C _ _ cc v hrv hg hq hc (andLeftValid g q v hg hq) (andRightValid g q v hg hq) pc
  have left:=curryValid g p R _ v hg hp hr
    (ctxThreeLawValid hl A B T R _ _ _ _ v hlv ha hb ht hr pa hB (weakenValid _ _ _ v hlv ht pt) pl)
  have right:=curryValid g q R _ v hg hq hr
    (ctxThreeLawValid hr' A S C R _ _ _ _ v hrv ha hs hc hr pa (weakenValid _ _ _ v hrv hs ps) hC pr)
  exact ctxOrElimValid _ _ _ _ _ _ v hg hp hq hr left right
#print axioms conjoinedReceiptValid
#print axioms disjoinedReceiptValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
