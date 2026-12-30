import StockD4GuardWidth
import StockD4LeafInfer

/-! Exact original Id source occurrence owns both ordered target rows.
Formula equality does not select an ambient shadow: guard prefix length
determines the two distinct numerical slots. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4IdRoof
open Bridge Code StockSponsor.PRA
open StockD4OldRootSigned (rootG FmPR pMap nMap aPR sPR roof_bytes)
open StockD4LeafInfer (firstArg tagWord single)
open StockSponsor.Static.Occurrence (target inferAt inputWord)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4OriginalTerminal (idSeat)
open StockModelOrderedCat (size len_app lookupAfter cat_is_app)
open StockModelEmptyGuardRoster (binary_m)
open StockD4CodeHeader (mk mkPR plan)
variable {M : Type} [Ops M] [Model M]

theorem sgn_eval (p c b x : M) (n : Bool) :
    at1 (if n then nMap else pMap) (pairN x (pairN p (pairN c b))) =
      (if n then sNegM else sPosM) (at1 FmPR (pairN x b)) := by
  let v := push (pairN x (pairN p (pairN c b))) Fin.elim0
  have v0 : v 0 = pairN x (pairN p (pairN c b)) := rfl
  cases n
  case false =>
    change eval (pNode1 17 (one FmPR
      (pair (one first (.proj 0)) (one inputWord.second.second.out.pr (one second (.proj 0)))))) v = _
    rw [pNode1E,oneE,pairE,oneE,Equations.proj,v0,fE,fstPair,oneE,oneE,Equations.proj,v0,gE,sndPair]
    change sPosM (at1 FmPR (pairN x (at1 inputWord.second.second.out.pr (pairN p (pairN c b))))) = _
    rw [StockD4OldRootSigned.s_eval]
    rfl
  case true =>
    change eval (pNode1 18 (one FmPR
      (pair (one first (.proj 0)) (one inputWord.second.second.out.pr (one second (.proj 0)))))) v = _
    rw [pNode1E,oneE,pairE,oneE,Equations.proj,v0,fE,fstPair,oneE,oneE,Equations.proj,v0,gE,sndPair]
    change sNegM (at1 FmPR (pairN x (at1 inputWord.second.second.out.pr (pairN p (pairN c b))))) = _
    rw [StockD4OldRootSigned.s_eval]
    rfl

theorem seq_fields (w A B : M) (h : at1 inferAt.out.pr w = StockModelCutInference.seqM A B) :
    at1 aPR w = A ∧ at1 sPR w = B := by
  let v := push w Fin.elim0
  constructor
  · change eval (field inferAt.out.pr 0) v = _
    rw [fieldE]
    change fieldM (at1 inferAt.out.pr w) 0 = _
    rw [h,StockModelCutInference.seqM,fieldM_cons_zero]
  · change eval (field inferAt.out.pr 1) v = _
    rw [fieldE]
    change fieldM (at1 inferAt.out.pr w) 1 = _
    rw [h,StockModelCutInference.seqM,fieldM_cons_succ,fieldM_cons_zero]

theorem roof (p c b : M) (tag : tagWord p = lit 0)
    (valid : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    let a := at1 FmPR (pairN (firstArg p) b)
    at1 target.out.pr w = StockRawAppend.app (at1 rootG w) (consN (sPosM a) (consN (sNegM a) Z)) := by
  intro w a
  have src := StockD4LeafInfer.id_actual p c b tag valid
  have flds := seq_fields w _ _ src
  rw [roof_bytes,flds.1,flds.2,single,StockModelPackedMap.cons,StockModelPackedMap.cons,
    StockModelPackedMap.nil,StockModelPackedMap.nil,binary_m,binary_m]
  have pos := sgn_eval p c b (firstArg p) false
  have neg := sgn_eval p c b (firstArg p) true
  change at1 pMap (pairN (firstArg p) w) = sPosM a at pos
  change at1 nMap (pairN (firstArg p) w) = sNegM a at neg
  rw [pos,neg]
  rw [cat_is_app,cat_is_app]
  -- Ordered append is associative; the right column has exact singleton.
  have assoc : StockRawAppend.app (StockRawAppend.app (at1 rootG w) (consN (sPosM a) Z))
      (consN (sNegM a) Z) = StockRawAppend.app (at1 rootG w)
        (StockRawAppend.app (consN (sPosM a) Z) (consN (sNegM a) Z)) :=
    StockModelOrderedCat.app_assoc _ _ _
  rw [assoc,StockRawAppend.app_cons,StockRawAppend.app_zero]

theorem ports (p c b : M) (tag : tagWord p = lit 0)
    (valid : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    let F := at1 target.out.pr w
    let a := at1 FmPR (pairN (firstArg p) b)
    let i := at1 idSeat w
    i <ₚ at1 lenPR F ∧ S i <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM (S i) F = sNegM a := by
  intro w F a i
  have fi : F = StockRawAppend.app (at1 rootG w) (consN (sPosM a) (consN (sNegM a) Z)) := roof p c b tag valid
  have ix : i = size (at1 rootG w) := StockD4GuardWidth.id_width w
  rw [fi,ix]
  have n : at1 lenPR (StockRawAppend.app (at1 rootG w) (consN (sPosM a) (consN (sNegM a) Z))) =
      S (S (size (at1 rootG w))) := by
    change size (StockRawAppend.app (at1 rootG w) _) = _
    rw [len_app,StockModelOrderedCat.size_cons,StockModelOrderedCat.size_cons,
      StockModelOrderedCat.size_zero,addS,addS,addZ]
  rw [n]
  refine ⟨leStep _,leR _,?_,?_⟩
  · rw [← addZ (size (at1 rootG w)),lookupAfter,valAtM_cons_Z]
  · have e : S (size (at1 rootG w)) = size (at1 rootG w) ⊕ₚ O := by
      change _ = _ ⊕ₚ S Z
      rw [addS,addZ]
    rw [e,lookupAfter]
    change valAtM (S Z) (consN (sPosM a) (consN (sNegM a) Z)) = _
    rw [valAtM_cons_S,valAtM_cons_Z]

def asm : PR 1 :=
  let w := PR.proj 0
  let b := inputWord.second.second.out.pr
  let a := one FmPR (pair (one (StockIndexedSourcePRBounds.srcField (.proj 0) 0) (one first w)) b)
  mkPR target.out.pr StockSponsor.Static.planPR (pNode3 11 idSeat (inc idSeat) a)

theorem emitted (p c b : M) :
  let w := pairN p (pairN c b)
  let F := at1 target.out.pr w
  let a := at1 FmPR (pairN (firstArg p) b)
  let i := at1 idSeat w
  at1 asm w = mk F (at1 StockSponsor.Static.planPR w) (node3M 11 i (S i) a) := by
  intro w F a i
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval asm v = _
  unfold asm
  rw [StockD4CodeHeader.packed,pNode3E,incE,oneE,pairE,oneE,oneE,Equations.proj,v0,fE]
  change mk F (at1 StockSponsor.Static.planPR w) (node3M 11 i (S i)
    (at1 FmPR (pairN (at1 (StockIndexedSourcePRBounds.srcField (.proj 0) 0) (Aperture.PRA.F w))
      (at1 inputWord.second.second.out.pr w)))) = _
  unfold w
  rw [fstPair,StockD4OldRootSigned.s_eval]
  have e : at1 (StockIndexedSourcePRBounds.srcField (.proj 0) 0) p = firstArg p := by
    unfold at1
    rw [StockD4LeafInfer.arg_eval,Equations.proj]
    rfl
  rw [e]

theorem actual (p c b : M) (tag : tagWord p = lit 0)
    (valid : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) (term : PR 2) :
    let w := pairN p (pairN c b)
    at2 (StockD4CanonicalCheck.codeOk term) (at1 asm w) (at1 target.out.pr w) = O ∧
      plan (at1 asm w) = at1 StockSponsor.Static.planPR w := by
  intro w
  let F := at1 target.out.pr w
  let a := at1 FmPR (pairN (firstArg p) b)
  let i := at1 idSeat w
  have ht : at1 StockSponsor.Static.Rules.opcode w = lit 0 := by
    rw [StockModelCompilerZero.opcode]
    exact tag
  have p0 := StockD4OriginalTerminal.id_plan w ht
  have fields := ports p c b tag valid
  rw [emitted p c b,StockD4CodeHeader.plan_mk]
  constructor
  · rw [p0]
    exact StockD4OriginalTerminal.link_here term F a i (S i) fields.1 fields.2.1 fields.2.2.1 fields.2.2.2
  · rfl

#print axioms roof
#print axioms ports
#print axioms actual
end Aperture.PRA.StockD4IdRoof
