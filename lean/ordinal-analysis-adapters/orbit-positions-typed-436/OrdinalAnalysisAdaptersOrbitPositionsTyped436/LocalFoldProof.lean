import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawHighInputPack
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawNodeFoldSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalFoldContract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

/-- One literal coordinate transport operation; the input is a local
vector in that actual occurrence, and the result is a global vector. -/
def PackCoordinateAt (b : I) : Prop := ∀ o,sys.contains o b→∀ t p k,NumRep (sys.label b) k→SLocal wf sys b o t p→
  SGlobal wf sys b t (rawPackCoordinateAt PL L (sys.package o) p k)
def PackCoordinateRep : Prop := ∀ b,PackCoordinateAt wf sys b

/-- The actual node record's fold and child fields. The child selection
is indexed by the exact observational numeral supplied to its callback. -/
structure FoldData (o : sys.Occ) where
  child : Term
  fieldEval : Silent (fieldAt (foldType PL L) 4 (sys.package o)) (rawNodeFold child)
  childEval : ∀ b (hb : lt b (sys.tag o)) k (hk : NumRep (sys.label b) k),
    Silent (.app child k) (rawUPack (sys.package (sys.child o b hb k hk)))
  childValue : ∀ b (hb : lt b (sys.tag o)) k (hk : NumRep (sys.label b) k), Value (sys.package (sys.child o b hb k hk))

theorem containsTrans (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) {b j : I} {o : sys.Occ} (h : lt b j) (ho : sys.contains o j) : lt b (sys.tag o) := by
  rcases ho with eq|lt
  · simpa [eq] using h
  · exact trans h lt

theorem localizeHighLaw (o : sys.Occ) (D : FoldData sys o)
    (b : I) (P : PackCoordinateAt wf sys b) (hb : lt b (sys.tag o)) (R : Ty) (k f : Term) (hk : NumRep (sys.label b) k)
    {X : Type v} (A : X→Term→Prop) (pre : ∀ {x y z},Silent y z→ A x z→A x y)
    (t : ClassTree wf b) (p : Term) (hp : SLocal wf sys b o t p) (x : X)
    (hf : ∀ w,SGlobal wf sys b t w→A x (.app f w)) :
    A x (.app (rawLocalizeHigh R (.app D.child k) k f) p) := by
  obtain ⟨v,ve,vv,vr⟩:=(slocalEq wf sys b o t p).mp hp
  have ne : sys.tag o≠b:=by intro eq;rw [eq] at hb;exact wf.irrefl.irrefl _ hb
  simp only [ne,ite_false,hb,dite_true] at vr
  let c:=sys.child o b hb k hk
  have loc : SLocal wf sys b c t (rawWApply (.app (rawBank v) k) (sys.package c)):=vr k hk
  have global:=P c (sys.childContains o b hb k hk) t _ k hk loc
  have run:=rawLocalizeHighRun R (.app D.child k) k f p v (sys.package c) ve vv (D.childEval b hb k hk) (D.childValue b hb k hk)
  exact pre run (hf _ global)

/-- Form the global high handler from the actual localized source
callback and a selected local answer algebra. -/
def localizedAnswer (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) (o : sys.Occ) (D : FoldData sys o) (j : I) (P : ∀ b,lt b j→PackCoordinateAt wf sys b) (ho : sys.contains o j)
    {R : Ty} (h : LAnswer wf sys j (fun c _=>SLocal wf sys c o) R) :
    LAnswer wf sys j (fun c _=>SGlobal wf sys c) R where
  kind:=h.kind
  zero:=h.zeroV
  succ:=h.succV
  num:=h.numV
  high:=rawNodeHighWrap R D.child h.highV
  zeroV:=h.zeroV
  succV:=h.succV
  numV:=h.numV
  highV:=rawNodeHighWrap R D.child h.highV
  zeroEval:=.refl _
  succEval:=.refl _
  numEval:=.refl _
  highEval:=.refl _
  zeroValue:=h.zeroValue
  succValue:=h.succValue
  numValue:=h.numValue
  highValue:=.lam _ _
  rep:=h.rep
  closePrefix:=h.closePrefix
  zeroLaw:=h.zeroLaw
  succLaw:=h.succLaw
  numLaw:=h.numLaw
  highLaw:=by
    intro c f k x hk hx hr
    obtain ⟨v,e,hv⟩:=hk
    apply h.closePrefix (silentAppL (silentAppR e (.lam _ _)) x)
    apply h.closePrefix (rawNodeHighWrapRun R D.child h.highV v x hv.1 hx)
    have hkv:NumRep (sys.label c.val) v:=⟨v,.refl _,hv⟩
    apply h.highLaw c f v _ hkv (.lam _ _)
    intro t p hp
    exact localizeHighLaw wf sys o D c.val (P c.val c.property) (containsTrans sys trans c.property ho) R v x hkv h.rep h.closePrefix t p hp (f t) (hr t)

theorem actualLocalFoldAtOfData (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) (j : I) (P : ∀ b,lt b j→PackCoordinateAt wf sys b) (D : ∀ o,FoldData sys o) :
    ∀ o,sys.contains o j→∀ (t : ClassTree wf j) x,STree wf sys j t x→∀ R (h : LAnswer wf sys j (fun c _=>SLocal wf sys c o) R),
      h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package o)) R) (h.handlers wf sys ++ [x])) := by
  intro o ho t x hx R h
  have d:=D o
  let a:=localizedAnswer wf sys trans o d j P ho h
  obtain ⟨v,xe,xv,xr⟩:=(streeEq wf sys j t x).mp hx
  have fv : STree wf sys j t v:=(streeEq wf sys j t v).mpr ⟨v,.refl _,xv,xr⟩
  apply h.closePrefix (silentApps (silentSpec d.fieldEval R) _)
  have e:=rawNodeFoldRun R d.child h.zero h.succ h.num h.high x h.zeroV h.succV h.numV h.highV v
    (.cons h.zeroEval h.zeroValue (.cons h.succEval h.succValue (.cons h.numEval h.numValue (.cons h.highEval h.highValue (.cons xe xv .nil)))))
  apply h.closePrefix e
  exact streeFold wf sys j t v fv a

theorem actualLocalFoldOfData (trans : (∀ {a b c : I},lt a b→lt b c→lt a c)) (P : PackCoordinateRep wf sys) (D : ∀ o,FoldData sys o) : LocalFoldRep wf sys :=
  fun j=>actualLocalFoldAtOfData wf sys trans j (fun b _=>P b) D

theorem highPackOfCoordinate (trans : ∀ {a b c : I},lt a b→lt b c→lt a c) (P : PackCoordinateRep wf sys) : HighPackRep wf sys := by
  intro b j o hbj ho bk f jk hb hf hj t p hp hv
  rw [highInputPackRaw]
  exact P b o (.inr (containsTrans sys trans hbj ho)) t p bk hb hp

#print axioms actualLocalFoldAtOfData
#print axioms actualLocalFoldOfData
end NativeLongAsk.IterativeCollapseTerms.Abstract
