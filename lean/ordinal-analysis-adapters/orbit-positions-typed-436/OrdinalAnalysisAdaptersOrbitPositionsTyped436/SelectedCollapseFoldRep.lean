import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (CTy)
open NativeQuery.NativeSelectedSemantics
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

/-- The actual four-handler Church fold, with one numerical output
function that simultaneously represents all requested class coordinates.
The operation laws are on the actual generated lexical fields; nothing
assumes the correctness of this fold itself. -/
def selectedCollapseAnswer (a : I) (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (P : HighPackRep wf sys) (cmp : Tm g [] [] CTy) (hc : TagCompareRep sys cmp.term) :
    LAnswer wf sys a (fun c _=>SGlobal wf sys c) CollapseR where
  kind:=collapseRG _ _
  zero:=(collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term
  succ:=(collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term
  num:=(collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term
  high:=(collapseHigh cmp).term
  zeroV:=(collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term
  succV:=(collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term
  numV:=(collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term
  highV:=(collapseHigh cmp).term
  zeroEval:=.refl _
  succEval:=.refl _
  numEval:=.refl _
  highEval:=.refl _
  zeroValue:=.lam _ _
  succValue:=.lam _ _
  numValue:=.lam _ _
  highValue:=.lam _ _
  rep:=fun t x=>CollapseFunctionRep wf sys (collapseRaw wf seed t) x
  closePrefix:=fun e h=>collapseFunctionPrefix wf sys _ e h
  zeroLaw:=collapseZeroSelected wf sys seed F
  succLaw:=fun t x h=>collapseSuccSelected wf sys seed F (collapseRaw wf seed t) x h
  numLaw:=fun f x hx h=>collapseNumSelected wf sys seed F (fun n=>collapseRaw wf seed (f n)) x hx h
  highLaw:=fun c f k x hk hx h=>collapseHighSelected wf sys seed F P cmp hc c.val k x hk hx (fun t=>collapseRaw wf seed (f t)) h

theorem collapseFoldSelected (a : I) (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (P : HighPackRep wf sys) (cmp : Tm g [] [] CTy) (hc : TagCompareRep sys cmp.term)
    (t : ClassTree wf a) (x : Tm g [] [] L) (hr : STree wf sys a t x.term) :
    CollapseFunctionRep wf sys (fun j=>collapse wf seed t j) (collapseFold x cmp).term := by
  let h:=selectedCollapseAnswer wf sys a seed F P cmp hc
  exact streeFold wf sys a t x.term hr h

theorem collapseFoldSelectedAt (a : I) (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed)
    (P : HighPackRep wf sys) (cmp : Tm g [] [] CTy) (hc : TagCompareRep sys cmp.term)
    (t : ClassTree wf a) (x : Tm g [] [] L) (hr : STree wf sys a t x.term) (j : I) (k : Term)
    (hk : NumRep (sys.label j) k) :
    SGlobal wf sys j (collapse wf seed t j) (.app (collapseFold x cmp).term k) :=
  collapseFunctionApply wf sys _ (collapseFoldSelected wf sys a seed F P cmp hc t x hr) j hk

#print axioms collapseFoldSelected
#print axioms collapseFoldSelectedAt
end NativeLongAsk.IterativeCollapseTerms.Abstract
