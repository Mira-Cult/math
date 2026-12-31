import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawOccurrences
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentations
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSelectedTrees
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat}
variable (sys : RawOccurrences I lt g)

/-- What is observable at a raw L fold. The result may be a numeral,
J tree, package, or any other relation with selected-prefix closure.
Handlers are actual typed values, and numerical/high inputs are tested
on their representation domains, not on canonical code syntax. -/
structure LAnswer (b : I) (lower : ∀ c,lt c b→ClassTree wf c→Term→Prop) (R : Ty) where
  kind : Graded g [] R .star
  zero : Term
  succ : Term
  num : Term
  high : Term
  zeroV : Term
  succV : Term
  numV : Term
  highV : Term
  zeroEval : Silent zero zeroV
  succEval : Silent succ succV
  numEval : Silent num numV
  highEval : Silent high highV
  zeroValue : Value zeroV
  succValue : Value succV
  numValue : Value numV
  highValue : Value highV
  rep : RawTree {c:I // lt c b} (fun c=>ClassTree wf c.val) → Term→Prop
  closePrefix : ∀ {t x y},Silent x y→ rep t y→ rep t x
  zeroLaw : rep .zero zeroV
  succLaw : ∀ t x,rep t x→ rep (.succ t) (.app succV x)
  numLaw : ∀ f x,Value x → (∀ n k,NumRep n k→ rep (f n) (.app x k))→ rep (.num f) (.app numV x)
  highLaw : ∀ c f k x,NumRep (sys.label c.val) k→Value x → (∀ t w,lower c.val c.property t w→ rep (f t) (.app x w))→
    rep (.high c f) (.app (.app highV k) x)

def LAnswer.handlers {b : I} {lower : ∀ c,lt c b→ClassTree wf c→Term→Prop} {R : Ty}
    (h : LAnswer wf sys b lower R) : List Term := [h.zero,h.succ,h.num,h.high]
def LAnswer.values {b : I} {lower : ∀ c,lt c b→ClassTree wf c→Term→Prop} {R : Ty}
    (h : LAnswer wf sys b lower R) : List Term := [h.zeroV,h.succV,h.numV,h.highV]
def LAnswer.run {b : I} {lower : ∀ c,lt c b→ClassTree wf c→Term→Prop} {R : Ty}
    (h : LAnswer wf sys b lower R) (t : Term) : Term := apps (.spec t R) (h.handlers wf sys)

/-- Selected operational strength of the class representation. This
cannot be derived from unrestricted beta conversion alone. -/
def SelectedTree (b : I) (lower : ∀ c,lt c b→ClassTree wf c→Term→Prop) (t : ClassTree wf b) (x : Term) : Prop :=
  ∃ v,Silent x v ∧ Value v ∧ ∀ R (h : LAnswer wf sys b lower R),h.rep (t.unroll wf) (h.run wf sys v)

def rawWApply (w m : Term) : Term := .app (.spec (.spec w PL) L) m
def rawBank (p : Term) : Term := rawProject [.arr CN W,L] (.arr CN W) 1 p
def rawTop (p : Term) : Term := rawProject [.arr CN W,L] L 0 p

/-- Local vectors actually normalize to values; at a larger root the
bank is tested only in the designated child and at any numeral of that
label. No value or totality requirement is imposed on unused fields. -/
noncomputable def selectedLocalAt [DecidableEq I] [DecidableRel lt] (b : I)
    (rep : ClassTree wf b→Term→Prop) : sys.Occ→ClassTree wf b→Term→Prop :=
  (rawOccurrenceWF sys wf).fix (C:=fun _ => ClassTree wf b→Term→Prop) (fun o lower t p =>
    ∃ v,Silent p v ∧ Value v ∧ if sys.tag o=b then rep t (rawTop v)
      else if h : lt b (sys.tag o) then
        ∀ k (hk : NumRep (sys.label b) k), let c := sys.child o b h k hk
          lower c (sys.childLess o b h k hk) t (rawWApply (.app (rawBank v) k) (sys.package c))
      else False)

structure SelectedSuite (b : I) where
  tree : ClassTree wf b→Term→Prop
  localRep : sys.Occ→ClassTree wf b→Term→Prop
  global : ClassTree wf b→Term→Prop

def selectedAt [DecidableEq I] [DecidableRel lt] (b : I) (below : ∀ c,lt c b→SelectedSuite wf sys c) : SelectedSuite wf sys b :=
  let tr := SelectedTree wf sys b (fun c h=>(below c h).global)
  let lr := selectedLocalAt wf sys b tr
  ⟨tr,lr,fun t w => ∃ v,Silent w v ∧ Value v ∧ ∀ o,sys.contains o b→ lr o t (rawWApply v (sys.package o))⟩

noncomputable def selectedRepresentations [DecidableEq I] [DecidableRel lt] (b : I) : SelectedSuite wf sys b :=
  wf.fix (C:=SelectedSuite wf sys) (fun b below=>selectedAt wf sys b below) b

theorem selectedRepresentationsEq [DecidableEq I] [DecidableRel lt] (b : I) :
    selectedRepresentations wf sys b=selectedAt wf sys b (fun c _=>selectedRepresentations wf sys c) := by
  unfold selectedRepresentations
  rw [WellFounded.fix_eq]

#print axioms selectedRepresentations
end NativeLongAsk.IterativeCollapseTerms.Abstract
