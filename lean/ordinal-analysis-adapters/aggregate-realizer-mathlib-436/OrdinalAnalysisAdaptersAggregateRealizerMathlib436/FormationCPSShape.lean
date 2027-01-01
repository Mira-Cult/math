import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationShapeCoding
import OrdinalAnalysisAdaptersAggregateClock436.ClockSourceShape

/-! Literal unannotated presentation of the existing CPS source-shape
compiler. No alternative reduction semantics is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderCPS NativeQuery.NativeAnnotationErasure NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def l (t : Term) : Term := .lam (.var 0) t
def v (i : Nat) : Term := .var i
def app := Term.app
def sh1 (t : Term) := t.ren (·+1)
def sh2 (t : Term) := t.ren (·+2)

def cpsReturn (t : Term) := l (app (v 0) (sh1 t))
def cpsApply (f x : Term) := l (app (sh1 f) (l (app (sh2 x) (l (app (app (v 1) (v 0)) (v 2))))))
def cpsSpec (f : Term) := l (app (sh1 f) (l (app (.spec (v 0) (.var 0)) (v 1))))
def cpsAsk (f : Term) (o p s : Nat) := l (app (sh1 f)
  (l (app (app (v (p+2)) (app (v (s+2)) (l (app (app (v 1) (shapeTerm sNumeralValue)) (v 2))))) (v (o+2)))))
abbrev Ports := Nat×Nat×Nat
def portsSucc (q : Ports) : Ports := (q.1+1,q.2.1+1,q.2.2+1)

def cpsShapeTerm (q : Ports) : Term→Term
  | .var i=>cpsReturn (v i)
  | .lam _ b=>cpsReturn (l (cpsShapeTerm (portsSucc q) b))
  | .app a b=>cpsApply (cpsShapeTerm q a) (cpsShapeTerm q b)
  | .gen _ b=>cpsReturn (.gen .star (cpsShapeTerm q b))
  | .spec a _=>cpsSpec (cpsShapeTerm q a)
  | .ask a=>cpsAsk (cpsShapeTerm q a) q.1 q.2.1 q.2.2

theorem cpsShapeTermExact (q : Ports) (t : Term) :
    shape (cpsShapeTerm q t)=compileShape q.1 q.2.1 q.2.2 (shape t) := by
  induction t generalizing q <;> simp [cpsShapeTerm,cpsReturn,cpsApply,cpsSpec,cpsAsk,portsSucc,l,v,app,
    sh1,sh2,shape,shapeRen,shapeTermExact,compileShape,sReturn,sApply,sSpec,sAsk,Shape.ren, *]

def paddedSourceShapeTerm (t : Term) : Term :=
  app (app (v 2) (app (v 5) (l (v 2)))) (app (cpsShapeTerm (1,2,5) t) (shapeTerm (shape rootContinuation)))

theorem paddedSourceShapeTermExact (t : Term) :
    shape (paddedSourceShapeTerm t)=padShape (compiledRoot t) := by
  simp [paddedSourceShapeTerm,app,v,l,shape,shapeTermExact,cpsShapeTermExact,padShape,compiledRoot]

theorem sh1Computable : Computable sh1 :=
  (renPlainComputable (P:=_root_.Unit) (r:=fun _ i=>i+1) (Computable.succ.comp Computable.snd)).comp
    ((Computable.const ()).pair Computable.id)
theorem sh2Computable : Computable sh2 :=
  (renPlainComputable (P:=_root_.Unit) (r:=fun _ i=>i+2) (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))).comp
    ((Computable.const ()).pair Computable.id)
theorem lC {A : Type} [Primcodable A] {f : A→Term} (h : Computable f) : Computable (fun a=>l (f a)) :=
  lamC (Computable.const (Ty.var 0)) h

theorem cpsReturnComputable : Computable cpsReturn :=
  lC (appC (Computable.const (v 0)) sh1Computable)
theorem cpsApplyComputable : Computable₂ cpsApply :=
  lC (appC (sh1Computable.comp Computable.fst) (lC (appC (sh2Computable.comp Computable.snd)
    (Computable.const (l (app (app (v 1) (v 0)) (v 2)))))))
theorem cpsSpecComputable : Computable cpsSpec :=
  lC (appC sh1Computable (Computable.const (l (app (.spec (v 0) (.var 0)) (v 1)))))

def cpsJoin (p : Ports×Term) (xs : List Term) : Term :=
  let (tag,i,_,_,_,_):=termFields p.2
  let a:=termSlot xs 0
  let b:=termSlot xs 1
  if tag=0 then cpsReturn (v i) else if tag=1 then cpsReturn (l a) else
  if tag=2 then cpsApply a b else if tag=3 then cpsReturn (.gen .star a) else
  if tag=4 then cpsSpec a else cpsAsk a p.1.1 p.1.2.1 p.1.2.2

theorem portsSuccComputable : Computable portsSucc :=
  (Computable.succ.comp Computable.fst).pair
    ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))

theorem cpsJoinComputable : Computable₂ cpsJoin := by
  let T := (Ports×Term)×List Term
  have F := termFieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hx := (termSlotPrim.comp (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 0)).to_comp
  have hy := (termSlotPrim.comp (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 1)).to_comp
  have ho : Computable (fun p:T=>p.1.1.1) := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hp : Computable (fun p:T=>p.1.1.2.1) := Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hs : Computable (fun p:T=>p.1.1.2.2) := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have v2 {a : T→Nat} (h:Computable a) : Computable (fun p=>v (a p+2)) :=
    termVarPR.to_comp.comp (Primrec.nat_add.to_comp.comp h (Computable.const 2))
  have H : Computable (fun p:T=>cpsAsk (termSlot p.2 0) p.1.1.1 p.1.1.2.1 p.1.1.2.2) :=
    lC (appC (sh1Computable.comp hx) (lC (appC (appC (v2 hp)
      (appC (v2 hs) (Computable.const (l (app (app (v 1) (shapeTerm sNumeralValue)) (v 2))))))
      (v2 ho))))
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (cpsReturnComputable.comp (termVarPR.to_comp.comp hi.to_comp))
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (cpsReturnComputable.comp (lC hx))
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (cpsApplyComputable.comp hx hy)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (cpsReturnComputable.comp (genC (Computable.const Kind.star) hx))
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp (cpsSpecComputable.comp hx) H))))

theorem cpsShapeTermComputable : Computable₂ cpsShapeTerm := by
  exact termStructuralComputable portsSuccComputable (.var 0) cpsJoin cpsJoinComputable
    (fun p=>cpsShapeTerm p.1 p.2) (fun p=>by rcases p with ⟨q,t⟩; cases t <;> rfl)

theorem paddedSourceShapeTermComputable : Computable paddedSourceShapeTerm :=
  appC (Computable.const (app (v 2) (app (v 5) (l (v 2)))))
    (appC (cpsShapeTermComputable.comp (Computable.const (1,2,5)) Computable.id)
      (Computable.const (shapeTerm (shape rootContinuation))))

#print axioms paddedSourceShapeTermExact
#print axioms paddedSourceShapeTermComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
