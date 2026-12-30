import StockSponsorPRADelayedUnaryRows

/-!
**Search terms** · binary children | original compiler return | rerooted source inference | exact mapper
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockModelSourceGrammar (Parsed cannot_zero)
open StockWordFields (nth)
open StockModelCompilerArm (same unarySlot oldCtx oldScope)
open StockModelCompilerOne (rawEntry rawTurn unaryTag)
open StockModelOriginalCutSelect (cutTable)
open StockModelCutFirstCall (src)
open StockD4InferChildEquation (childTable)
open StockSponsor.Static (planPR)
open StockSponsor.Static.Rules (opcode)
open Aperture.Code (left right)


open StockModelCutInferRow (input4)
def finishTwo (bill : PR 1) := one bill
  (pair (pair (one (right src) (left src)) (right src)) (one (left src) (left src)))

def BinaryBill (j : Nat) (bill : PR 1) : Prop :=
  ∃ d, cutTable[j]? = some d ∧ d.entry = rawEntry (same 1) ∧
    d.turn = StockModelCompilerTwo.rawTurn (same 1) (same 2) (finishTwo bill)

theorem answerPair (p c b a x v : M) (parse : Parsed .proof p)
    (non : Aperture.PRA.head p ≠ lit 20 ∧ Aperture.PRA.head p ≠ lit 22)
    (bit : a = Z ∨ a = O)
    (ask : at2 StockModelCompilerAtlas.askAt (pairN p (pairN c b)) a = S x)
    (prev : previous baseOk (pairN p (pairN c b)) a v) :
    wanted baseOk x v ∧ at3 childTable p c a = at1 inferAt.out.pr x ∧
    Aperture.PRA.F (StockModelCompilerChild.fetched x) = Z := by
  obtain ⟨_,_,_,_,_,e,parsed,state⟩ := StockD4SourceAsked.deck p c b a x parse non bit ask
  refine ⟨fetched prev ask,?_,StockModelCompilerTotal.exact x ?_⟩
  · rw [StockD4InferChildEquation.child_eval,state,condS,predS,fstPair,sndPair,e,
      StockModelCutRootSequent.infer_model]
    rfl
  · rw [e,fstPair]; exact parsed

def duo (w L R l r : M) := packet w (pairN L (plan l)) (pairN R (plan r))

theorem binary (j : Nat) (bill : PR 1) (bytes : BinaryBill j bill)
    (old : j < 19) (p c b l r : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit j)
    (hl : previous baseOk (pairN p (pairN c b)) Z l)
    (hr : previous baseOk (pairN p (pairN c b)) O r) :
    let w := pairN p (pairN c b)
    let x := pairN (nth p 1) (pairN c b)
    let y := pairN (nth p 2) (pairN c b)
    wanted baseOk x l ∧ wanted baseOk y r ∧
    at3 childTable p c Z = at1 inferAt.out.pr x ∧
    at3 childTable p c O = at1 inferAt.out.pr y ∧
    at1 planPR w = at1 bill (duo w (at1 inferAt.out.pr x) (at1 inferAt.out.pr y) l r) := by
  intro w x y
  obtain ⟨d,sel,st,turn⟩ := bytes
  have op : at1 opcode w = lit j := (StockModelCompilerZero.opcode p c b).trans tag
  obtain ⟨a,b'⟩ := StockModelCompilerAtlas.arityTwo w j d op sel (same 1) (same 2)
    (finishTwo bill) st turn
  have non : Aperture.PRA.head p ≠ lit 20 ∧ Aperture.PRA.head p ≠ lit 22 := by
    rw [tag]; exact ⟨lit_ne (by omega),lit_ne (by omega)⟩
  have L := answerPair p c b Z _ l parse non (.inl rfl) a hl
  have R := answerPair p c b O _ r parse non (.inr rfl) b' hr
  have proof := StockModelCompilerTwo.result_from w j op d sel (same 1) (same 2)
    (finishTwo bill) st turn
    (StockModelCompilerArm.earlier 1 (by decide) oldCtx oldScope p c b parse)
    (StockModelCompilerArm.earlier 2 (by decide) oldCtx oldScope p c b parse) L.2.2 R.2.2
  have lq : at1 (same 1) w = x := StockModelCompilerArm.same_value _ _ _ _
  have rq : at1 (same 2) w = y := StockModelCompilerArm.same_value _ _ _ _
  rw [lq] at L
  rw [rq] at R
  refine ⟨L.1,R.1,L.2.1,R.2.1,?_⟩
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [proof,sndPair,StockModelCutExactChildPlan.response,StockModelCutExactChildPlan.response,
    lq,rq,← L.1.2,← R.1.2]
  unfold duo packet
  generalize pairN (at1 inferAt.out.pr x) (plan l) = u
  generalize pairN (at1 inferAt.out.pr y) (plan r) = v
  unfold finishTwo left right src at1
  have ve : push (pairN (pairN w u) v) Fin.elim0 0 = pairN (pairN w u) v := rfl
  simp only [oneE,pairE,Equations.proj,ve,fE,gE,fstPair,sndPair]
  have vs : push (pairN w u) Fin.elim0 0 = pairN w u := rfl
  unfold at1
  simp only [oneE,Equations.proj,vs,fE,gE,fstPair,sndPair]

def binaryEmit (s : Shell) : PR 3 :=
  let w := PR.proj 0
  let q := fun i => one inferAt.out.pr (one (same i) w)
  let x := pair (pair (pair (q 1) (field (.proj 1) 2)) (pair (q 2) (field (.proj 2) 2))) w
  Shell.emit x (.proj 1) (.proj 2) s (one target.out.pr w)

theorem binary_emit (s : Shell) (p c b l r : M) :
    let w := pairN p (pairN c b)
    let x := pairN (nth p 1) (pairN c b)
    let y := pairN (nth p 2) (pairN c b)
    let a := duo w (at1 inferAt.out.pr x) (at1 inferAt.out.pr y) l r
    at1 Static.planPR w = at1 s.bill a →
    s.Good a l r (at1 target.out.pr w) →
    wanted baseOk w (at3 (binaryEmit s) w l r) := by
  intro w x y a price good
  let v := push w (push l (push r Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = l := rfl
  have v2 : v 2 = r := rfl
  let arg : PR 3 := pair (pair (pair (one inferAt.out.pr (one (same 1) (.proj 0)))
    (field (.proj 1) 2)) (pair (one inferAt.out.pr (one (same 2) (.proj 0)))
    (field (.proj 2) 2))) (.proj 0)
  have ar : eval arg v = a := by
    unfold arg
    simp only [pairE,oneE,fieldE,Equations.proj,v0,v1,v2]
    unfold w; rw [StockModelCompilerArm.same_value,StockModelCompilerArm.same_value]; rfl
  have result := good arg (.proj 1) (.proj 2) (one target.out.pr (.proj 0)) v ar
    (by rw [Equations.proj,v1]) (by rw [Equations.proj,v2]) (by rw [oneE,Equations.proj,v0])
  exact ⟨result.1,result.2.trans price.symm⟩

theorem binary_row (j : Nat) (s : Shell) (h : j < 19) (bytes : BinaryBill j s.bill)
    (localProof : ∀ p c b q t l r : M, p ≠ Z → Aperture.PRA.head p = lit j →
      let w := pairN p (pairN c b)
      let x := pairN q (pairN c b)
      let y := pairN t (pairN c b)
      let R := at1 inferAt.out.pr y
      let L := at1 inferAt.out.pr x
      at1 inferAt.out.pr w = eval StockIndexedSourcePRInferLocal.localPR (input4 p c L R) →
      at1 inferAt.out.pr w ≠ Z → wanted baseOk x l → wanted baseOk y r →
      s.Good (duo w L R l r) l r (at1 target.out.pr w)) :
    Row (M:=M) j (binaryEmit s) := by
  intro p c b l r parse tag live hl hr w
  obtain ⟨ok,ok',inf,inf',price⟩ := binary j s.bill bytes h p c b l r parse tag hl hr
  have nz : p ≠ Z := fun e => StockModelSourceGrammar.cannot_zero (e ▸ parse)
  have tr := StockD4InferChildEquation.source p c b parse
  rw [StockD4InferStrict.plainShape p c _ _ j tag nz h,inf,inf'] at tr
  exact binary_emit s p c b l r price (localProof p c b _ _ l r nz tag tr live ok ok')

#print axioms binary_row
end StockSponsor.PRA.Delayed
