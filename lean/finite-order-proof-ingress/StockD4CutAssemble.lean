import StockD4OldRootSigned
import StockD4FrameStructure
import StockD4ScopedStructural
import StockD4CutRootAccepted

/-! Actual numerical source-local Cut emitter at arbitrary authored context
and nominal scope. Same old Plan and real historical left/right route
words. The *only* unresolved premises are exact signed ordered geometry
and kind of the exposed pivot/parent at this occurrence. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4CutAssemble
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (mk mkPR frame plan)
open StockD4ScopedFamilyCode (codeOk)
open StockD4FrameSort (frameOk)
open StockModelCutSource (cutWord)
open StockModelSourceGrammar (Parsed)
open StockSponsor.Static (planPR)
open StockSponsor.Static.Occurrence (target)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRArithmetic (field)
open StockModelCutBillShape (lroute rroute)
open StockModelCutFinish (billRaw)
open StockModelCutCompilerInduction (replyPacket)
open StockModelCutSecondCall (responseRaw argRightRaw)
open StockModelCutFirstCall (argLeftRaw)
open StockModelCompilerChild (fetched)
open StockD4OldRootSigned (FmPR)
open StockModelInferTableAt (at_three)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

def packetPR : PR 3 :=
  let w := PR.proj 0
  let l := one (responseRaw argLeftRaw) (pair w (field (.proj 1) 2))
  let r := one (responseRaw argRightRaw) (pair w (field (.proj 2) 2))
  pair (pair l r) w

def pivotPR : PR 1 :=
  one FmPR (pair (field (one first (.proj 0)) 1) (one second (one second (.proj 0))))

def wrap (F D is c : M) : M := mk F (thinM is (plan c)) (node3M 0 is D c)
def wrapPR {k : Nat} (F is c : PR k) : PR k :=
  mkPR F (pNode1 7 (pNode2 11 is (field c 2))) (pNode3 0 is (field c 1) c)

def buildPR : PR 3 :=
  let w := PR.proj 0
  let F := one target.out.pr w
  let a := one pivotPR w
  let lp := one lroute packetPR
  let rp := one rroute packetPR
  mkPR F (one planPR w) (pNode3 1 a
    (wrapPR (pushPR (pNode1 18 a) F) lp (.proj 1))
    (wrapPR (pushPR (pNode1 17 a) F) rp (.proj 2)))

theorem packet (w l r : M) :
    at3 packetPR w l r = replyPacket w (plan l) (plan r) := by
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  have v2 : v 2 = r := rfl
  change eval packetPR v = _
  unfold packetPR replyPacket
  rw [pairE,pairE,oneE,oneE,pairE,pairE,fieldE,fieldE,Equations.proj,Equations.proj,
    Equations.proj,v0,v1,v2]
  rfl

theorem pivot (p c b : M) : at1 pivotPR (pairN p (pairN c b)) =
    at1 FmPR (pairN (nth p 1) b) := by
  let v := push (pairN p (pairN c b)) Fin.elim0
  have v0 : v 0 = pairN p (pairN c b) := rfl
  change eval pivotPR v = _
  unfold pivotPR
  rw [oneE,pairE,StockWordFields.field_model,oneE,oneE,oneE,Equations.proj,v0,
    fE,gE,gE,fstPair,sndPair,sndPair]

theorem wrap_eval {k : Nat} (F is c : PR k) (v : Fin k → M) :
    eval (wrapPR F is c) v = wrap (eval F v) (frame (eval c v)) (eval is v) (eval c v) := by
  unfold wrapPR wrap frame plan
  rw [StockD4CodeHeader.packed,pNode1E,pNode2E,pNode3E,fieldE,fieldE]
  rfl

theorem emitted (w l r : M) :
    let F := at1 target.out.pr w
    let a := at1 pivotPR w
    let rr := replyPacket w (plan l) (plan r)
    at3 buildPR w l r = mk F (at1 planPR w) (node3M 1 a
      (wrap (consN (sNegM a) F) (frame l) (at1 lroute rr) l)
      (wrap (consN (sPosM a) F) (frame r) (at1 rroute rr) r)) := by
  intro F a rr
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  have v2 : v 2 = r := rfl
  change eval buildPR v = _
  unfold buildPR
  rw [StockD4CodeHeader.packed,pNode3E,wrap_eval,wrap_eval]
  have pr : eval packetPR v = rr := packet w l r
  simp only [StockSponsor.PRA.pushE,pNode1E,oneE,Equations.proj,v0,v1,v2,pr]
  rfl

theorem plan_eq (A L R c b l r : M) (parse : Parsed .proof (cutWord A L R))
    (lp : plan l = at1 planPR (pairN L (pairN c b)))
    (rp : plan r = at1 planPR (pairN R (pairN c b))) :
    let w := pairN (cutWord A L R) (pairN c b)
    let rr := replyPacket w (plan l) (plan r)
    at1 planPR w = cutM (thinM (at1 lroute rr) (plan l)) (thinM (at1 rroute rr) (plan r)) := by
  intro w rr
  have fields := StockModelCutSource.cut_fields A L R parse
  have lef := StockModelCompilerTotal.exact (pairN L (pairN c b))
    (show Parsed .proof (F (pairN L (pairN c b))) from by rw [fstPair]; exact fields.2.1)
  have rit := StockModelCompilerTotal.exact (pairN R (pairN c b))
    (show Parsed .proof (F (pairN R (pairN c b))) from by rw [fstPair]; exact fields.2.2.1)
  have source := StockModelCutCompilerInduction.exact A L R c b parse lef rit
  change fetched w = pairN Z (at1 billRaw (replyPacket w
    (at1 planPR (pairN L (pairN c b))) (at1 planPR (pairN R (pairN c b))))) at source
  rw [← lp,← rp] at source
  have e : at1 planPR w = at1 billRaw rr := by
    rw [StockModelOriginalCompiler.exact]
    change G (fetched w) = _
    rw [source,sndPair]
  rw [e]
  change at1 billRaw (pairN
    (pairN (at1 (responseRaw argLeftRaw) (pairN w (plan l)))
      (at1 (responseRaw argRightRaw) (pairN w (plan r)))) w) = _
  rw [StockModelCutBillShape.exact]
  rw [StockModelCutExactChildPlan.response,StockModelCutExactChildPlan.response,sndPair,sndPair]
  unfold rr replyPacket cutM thinM StockModelCutBillShape.viewPlan StockStackScore.withOne StockStackScore.withTwo planReserveM planRouteM planPushM argFnM
  rw [StockModelCutExactChildPlan.response,StockModelCutExactChildPlan.response]
  rfl

theorem accepts (A L R c b l r : M) (parse : Parsed .proof (cutWord A L R))
    (lp : plan l = at1 planPR (pairN L (pairN c b)))
    (rp : plan r = at1 planPR (pairN R (pairN c b))) :
    let w := pairN (cutWord A L R) (pairN c b)
    let F := at1 target.out.pr w
    let a := at1 pivotPR w
    let rr := replyPacket w (plan l) (plan r)
    let li := at1 lroute rr
    let ri := at1 rroute rr
    at1 frameOk F = O →
    at1 frameOk (consN (sNegM a) F) = O →
    at1 frameOk (consN (sPosM a) F) = O →
    (∀ j : M, j <ₚ at1 lenPR li → valAtM j li <ₚ at1 lenPR (consN (sNegM a) F)) →
    (∀ j : M, j <ₚ at1 lenPR ri → valAtM j ri <ₚ at1 lenPR (consN (sPosM a) F)) →
    selectRowsM li (consN (sNegM a) F) = frame l →
    selectRowsM ri (consN (sPosM a) F) = frame r →
    at2 codeOk l (frame l) = O → at2 codeOk r (frame r) = O →
    at2 codeOk (at3 buildPR w l r) F = O ∧ at1 planPR w = plan (at3 buildPR w l r) := by
  intro w F a rr li ri top left right lbound rbound lselect rselect hl hr
  rw [emitted]
  change at2 codeOk (mk F (at1 planPR w)
     (node3M 1 a (wrap (consN (sNegM a) F) (frame l) li l)
                 (wrap (consN (sPosM a) F) (frame r) ri r))) F = O ∧
    at1 planPR w = plan (mk F (at1 planPR w) _)
  constructor
  · have eq := plan_eq A L R c b l r parse lp rp
    change at1 planPR w = cutM (thinM li (plan l)) (thinM ri (plan r)) at eq
    have pl : plan (wrap (consN (sNegM a) F) (frame l) li l) = thinM li (plan l) :=
      StockD4CodeHeader.plan_mk _ _ _
    have pr : plan (wrap (consN (sPosM a) F) (frame r) ri r) = thinM ri (plan r) :=
      StockD4CodeHeader.plan_mk _ _ _
    have hL : at2 codeOk (wrap (consN (sNegM a) F) (frame l) li l)
        (consN (sNegM a) F) = O :=
      StockD4ScopedStructural.thin _ _ _ _ left lbound lselect hl
    have hR : at2 codeOk (wrap (consN (sPosM a) F) (frame r) ri r)
        (consN (sPosM a) F) = O :=
      StockD4ScopedStructural.thin _ _ _ _ right rbound rselect hr
    rw [eq,← pl,← pr]
    exact StockD4ScopedStructural.cut _ _ _ _ top hL hR
  · rw [StockD4CodeHeader.plan_mk]

#print axioms accepts
#print axioms emitted
#print axioms plan_eq
end Aperture.PRA.StockD4CutAssemble
