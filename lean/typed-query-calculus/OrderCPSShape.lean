import NativeAnnotationErasure
import OrderCPSCompiler
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk NativeQuery.NativeAnnotationErasure

def sReturn (v : Shape) : Shape :=
  .lam (.app (.var 0) (v.ren (·+1)))

def sApply (f x : Shape) : Shape :=
  .lam (.app (f.ren (·+1))
    (.lam (.app (x.ren (·+2))
      (.lam (.app (.app (.var 1) (.var 0)) (.var 2))))))

def sSpec (f : Shape) : Shape :=
  .lam (.app (f.ren (·+1)) (.lam (.app (.spec (.var 0)) (.var 1))))

def sNumeralValue : Shape := shape (numeralValue (.var 0) (.var 0))

def sAsk (f one plus sum : Shape) : Shape :=
  .lam (.app (f.ren (·+1))
    (.lam (.app (.app (plus.ren (·+2))
      (.app (sum.ren (·+2)) (.lam
        (.app (.app (.var 1) sNumeralValue) (.var 2)))))
      (one.ren (·+2)))))

/-- Erasure of the actual typed compiler. Primitive indices refer to
the same ordinary root terms. This is not a second proof system. -/
def compileShape (o p s : Nat) : Shape → Shape
  | .var i => sReturn (.var i)
  | .lam b => sReturn (.lam (compileShape (o+1) (p+1) (s+1) b))
  | .app f x => sApply (compileShape o p s f) (compileShape o p s x)
  | .gen b => sReturn (.gen (compileShape o p s b))
  | .spec f => sSpec (compileShape o p s f)
  | .ask f => sAsk (compileShape o p s f) (.var o) (.var p) (.var s)

theorem returnShape (R A : Ty) (v : Term) : shape (returnValue R A v)=sReturn (shape v) := by
  simp [returnValue,sReturn,shape,shapeRen]

theorem applyShape (R A B : Ty) (f x : Term) :
    shape (applyComp R A B f x)=sApply (shape f) (shape x) := by
  simp [applyComp,sApply,shape,shapeRen]

theorem specShape (R : Ty) (k : Kind) (b a : Ty) (f : Term) :
    shape (typeApplyComp R k b a f)=sSpec (shape f) := by
  simp [typeApplyComp,sSpec,shape,shapeRen]

theorem numeralValueShape (R : Ty) (n : Term) :
    shape (numeralValue R n)=shape (numeralValue (.var 0) n) := by
  simp [numeralValue,shape]

theorem askShape (R A : Ty) (f one plus sum : Term) :
    shape (askComp R A f one plus sum)=sAsk (shape f) (shape one) (shape plus) (shape sum) := by
  simp [askComp,sAsk,shape,shapeRen,numeralValueShape,sNumeralValue]

theorem Compiles.shapeExact {R A : Ty} {one plus sum t q : Term}
    (h : Compiles R one plus sum A t q) {o p s : Nat}
    (ho : shape one=.var o) (hp : shape plus=.var p) (hs : shape sum=.var s) :
    shape q=compileShape o p s (shape t) := by
  induction h generalizing o p s with
  | var => exact returnShape _ _ _
  | lam h ih =>
    have h' := ih (o:=o+1) (p:=p+1) (s:=s+1)
      (by rw [shapeRen,ho];rfl) (by rw [shapeRen,hp];rfl) (by rw [shapeRen,hs];rfl)
    simp [lambdaComp,returnShape,shape,compileShape,h']
  | app h₁ h₂ ia ib =>
    simp [applyShape,shape,compileShape,ia ho hp hs,ib ho hp hs]
  | gen h ih =>
    have h' := ih (o:=o) (p:=p) (s:=s)
      (by rw [shapeTyRen,ho]) (by rw [shapeTyRen,hp]) (by rw [shapeTyRen,hs])
    simp [genComp,returnShape,shape,compileShape,h']
  | spec h ih => simp [specShape,shape,compileShape,ih ho hp hs]
  | ask h ih => simp [askShape,shape,compileShape,ih ho hp hs,ho,hp,hs]
  | conv h _ ih => exact ih ho hp hs

#print axioms Compiles.shapeExact
end NativeLongAsk.OrderCPS