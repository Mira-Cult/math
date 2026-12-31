import OrderCPSShape
import OrderTraversalShape
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S

theorem liftRenOne (t : Shape) (r : Nat→Nat) :
    (t.ren (·+1)).ren (NativeLongAsk.upRen r)=(t.ren r).ren (·+1) := by
  rw [renComp,renComp]
  rfl

theorem liftRenTwo (t : Shape) (r : Nat→Nat) :
    (t.ren (·+2)).ren (NativeLongAsk.upRen (NativeLongAsk.upRen r))=(t.ren r).ren (·+2) := by
  rw [renComp,renComp]
  rfl

theorem liftSubTwo (t : Shape) (f : Nat→Shape) :
    (t.ren (·+2)).sub (Shape.upSub (Shape.upSub f))=(t.sub f).ren (·+2) := by
  rw [subRen,renSub]
  congr
  funext i
  simp [Shape.upSub,renComp,Nat.add_assoc]

theorem sReturnRen (v : Shape) (r : Nat→Nat) :
    (sReturn v).ren r=sReturn (v.ren r) := by
  simp [sReturn,Shape.ren,liftRenOne,NativeLongAsk.upRen]

theorem sReturnSub (v : Shape) (f : Nat→Shape) :
    (sReturn v).sub f=sReturn (v.sub f) := by
  simp [sReturn,Shape.sub,Shape.upSub,subLift]

theorem sApplyRen (f x : Shape) (r : Nat→Nat) :
    (sApply f x).ren r=sApply (f.ren r) (x.ren r) := by
  simp [sApply,Shape.ren,liftRenOne,liftRenTwo,NativeLongAsk.upRen]

theorem sApplySub (f x : Shape) (s : Nat→Shape) :
    (sApply f x).sub s=sApply (f.sub s) (x.sub s) := by
  simp only [sApply,Shape.sub,subLift,liftSubTwo]
  rfl

theorem sSpecRen (f : Shape) (r : Nat→Nat) :
    (sSpec f).ren r=sSpec (f.ren r) := by
  simp [sSpec,Shape.ren,liftRenOne,NativeLongAsk.upRen]

theorem sSpecSub (f : Shape) (s : Nat→Shape) :
    (sSpec f).sub s=sSpec (f.sub s) := by
  simp only [sSpec,Shape.sub,subLift]
  rfl

theorem sNumeralClosed : ClosedAt 1 sNumeralValue := by
  simp [sNumeralValue,numeralValue,shape,ClosedAt,shapeRen,shapeTyRen,Shape.ren]

theorem sAskRen (f o p s : Shape) (r : Nat→Nat) :
    (sAsk f o p s).ren r=sAsk (f.ren r) (o.ren r) (p.ren r) (s.ren r) := by
  have h := renClosed sNumeralClosed (NativeLongAsk.upRen (NativeLongAsk.upRen (NativeLongAsk.upRen r))) (by
    intro i hi
    have e : i=0 := by omega
    subst i
    rfl)
  simp only [sAsk,Shape.ren,liftRenOne,liftRenTwo,h]
  rfl

theorem sAskSub (f o p s : Shape) (r : Nat→Shape) :
    (sAsk f o p s).sub r=sAsk (f.sub r) (o.sub r) (p.sub r) (s.sub r) := by
  have h := subClosed sNumeralClosed (Shape.upSub (Shape.upSub (Shape.upSub r))) (by
    intro i hi
    have e : i=0 := by omega
    subst i
    rfl)
  simp only [sAsk,Shape.sub,subLift,liftSubTwo,h]
  rfl

theorem compileShapeRen (o p s : Nat) (t : Shape) (r : Nat→Nat) :
    (compileShape o p s t).ren r=compileShape (r o) (r p) (r s) (t.ren r) := by
  induction t generalizing o p s r with
  | var i=>simp [compileShape,Shape.ren,sReturnRen]
  | lam b ih=>
    simp only [compileShape,sReturnRen,Shape.ren]
    rw [ih]
    rfl
  | app f x ihf ihx=>simp [compileShape,Shape.ren,sApplyRen,ihf,ihx]
  | gen b ih=>simp [compileShape,Shape.ren,sReturnRen,ih]
  | spec f ih=>simp [compileShape,Shape.ren,sSpecRen,ih]
  | ask f ih=>simp [compileShape,Shape.ren,sAskRen,ih]

/-- On value substitutions the actual CPS compiler commutes with
substitution. The ordinary operator variables are tracked explicitly
through every binder. The premise excludes substitutions by effectful
computations. -/
theorem compileShapeSub (t : Shape) (o p s o' p' s' : Nat)
    (σ τ : Nat→Shape)
    (hv : ∀ i,compileShape o' p' s' (σ i)=sReturn (τ i))
    (ho : τ o=.var o') (hp : τ p=.var p') (hs : τ s=.var s') :
    (compileShape o p s t).sub τ=compileShape o' p' s' (t.sub σ) := by
  induction t generalizing o p s o' p' s' σ τ with
  | var i=>simp [compileShape,Shape.sub,sReturnSub,hv]
  | lam b ih =>
    simp only [compileShape,sReturnSub,Shape.sub]
    have hh : ∀ i,compileShape (o'+1) (p'+1) (s'+1) (Shape.upSub σ i)=sReturn (Shape.upSub τ i) := by
      intro i
      cases i with
      | zero=>rfl
      | succ i =>
        simp only [Shape.upSub]
        rw [←compileShapeRen o' p' s' (σ i) (·+1),hv,sReturnRen]
    have h := ih (o+1) (p+1) (s+1) (o'+1) (p'+1) (s'+1)
      (Shape.upSub σ) (Shape.upSub τ) hh
      (by simp [Shape.upSub,ho,Shape.ren]) (by simp [Shape.upSub,hp,Shape.ren]) (by simp [Shape.upSub,hs,Shape.ren])
    rw [h]
  | app f x ihf ihx=>simp [compileShape,Shape.sub,sApplySub,ihf _ _ _ _ _ _ _ _ hv ho hp hs,ihx _ _ _ _ _ _ _ _ hv ho hp hs]
  | gen b ih=>simp [compileShape,Shape.sub,sReturnSub,ih _ _ _ _ _ _ _ _ hv ho hp hs]
  | spec f ih=>simp [compileShape,Shape.sub,sSpecSub,ih _ _ _ _ _ _ _ _ hv ho hp hs]
  | ask f ih=>simp [compileShape,Shape.sub,sAskSub,ih _ _ _ _ _ _ _ _ hv ho hp hs,ho,hp,hs]

#print axioms compileShapeRen
#print axioms compileShapeSub
end NativeLongAsk.OrderCPS