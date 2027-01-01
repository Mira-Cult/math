import ArithmeticCalculusL2.HilbertLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped Z3Source
noncomputable section
variable {n r:Nat}{G:List (F n r)}{x y z:N n}
def eqSymm (p:Typed G (.eq x y)):Typed G (.eq y x):=by
 have a:=eqSubstN (r:=r) (.eq (.atN 0) x.num) x y
 have a':Typed (r:=r) [] (.imp (.eq x y) (.imp (.eq x x) (.eq y x))):=by simpa [F.sub,F.run,N.run,N.drop] using a
 exact applyImp (applyImp (closedHyp a' G) p) (closedHyp (eqReflN x) G)

def eqTrans (p:Typed G (.eq x y))(q:Typed G (.eq y z)):Typed G (.eq x z):=by
 have a:=eqSubstN (r:=r) (.eq x.num (.atN 0)) y z
 have a':Typed (r:=r) [] (.imp (.eq y z) (.imp (.eq x y) (.eq x z))):=by simpa [F.sub,F.run,N.run,N.drop] using a
 exact applyImp (applyImp (closedHyp a' G) q) p

def succCong (p:Typed G (.eq x y)):Typed G (.eq (.succ x) (.succ y)):=by
 have a:=eqSubstN (r:=r) (.eq (.succ x.num) (.succ (.atN 0))) x y
 have a':Typed (r:=r) [] (.imp (.eq x y) (.imp (.eq (.succ x) (.succ x)) (.eq (.succ x) (.succ y)))):=by
   simpa [F.sub,F.run,N.run,N.drop] using a
 exact applyImp (applyImp (closedHyp a' G) p) (closedHyp (eqReflN (.succ x)) G)

def addCongRight (t:N n)(p:Typed G (.eq x y)):Typed G (.eq (.add t x) (.add t y)):=by
 have a:=eqSubstN (r:=r) (.eq (.add t.num x.num) (.add t.num (.atN 0))) x y
 have a':Typed (r:=r) [] (.imp (.eq x y) (.imp (.eq (.add t x) (.add t x)) (.eq (.add t x) (.add t y)))):=by
   simpa [F.sub,F.run,N.run,N.drop] using a
 exact applyImp (applyImp (closedHyp a' G) p) (closedHyp (eqReflN (.add t x)) G)

def nextBody (a:F (n+1) r):F (n+1) r:=
 a.run (Fin.cases (.succ (.atN 0)) (fun i=>.atN i.succ)) id

theorem nextBodyRaw (a:F (n+1) r):(nextBody a).raw=a.raw.substSucc:=by
 let w:N (n+1):=.succ (.atN 0)
 let z:=(a.run (up (shift (n:=n))) id).sub w
 have eqraw:z.raw=a.raw.substSucc:=by
   unfold z Fm.substSucc
   rw [F.rawSub,(shift0 (n:=n)).bound.form]
   rfl
 have eq:z=nextBody a:=by
   unfold z nextBody F.sub
   rw [F.chain]
   congr 1
   funext i;cases i using Fin.cases <;>rfl
 exact eq ▸ eqraw

def inductionN (a:F (n+1) r)(h:a.flat):
 Typed [] (.imp (a.sub .zero) (.imp (.allN (.imp a (nextBody a))) (.allN a))):=by
 change Checked [n,r] [] [Fm.imp (a.sub .zero).raw (Fm.imp (.all .nat (.imp a.raw (nextBody a).raw)) (.all .nat a.raw))]
 rw [F.rawSub,nextBodyRaw]
 exact Checked.induction [n,r] a.raw rfl a.wf h

def indUse (a:F (n+1) r)(h:a.flat)
 (base:Typed G (a.sub .zero))(step:Typed G (.allN (.imp a (nextBody a)))):Typed G (.allN a):=
 applyImp (applyImp (closedHyp (inductionN a h) G) base) step

def hasPred (n r:Nat):F (n+1) r:=.or (.eq (.atN 0) .zero) (.exN (.eq (.atN 1) (.succ (.atN 0))))
theorem predFlat (n r:Nat):(hasPred n r).flat:=rfl

def everyPred (n r:Nat):Typed [] (.allN (hasPred n r)):=by
 apply indUse (hasPred n r) (predFlat n r)
 · change Typed [] (.or (.eq .zero .zero) (.exN (.eq .zero (.succ (.atN 0)))))
   exact orIntroL (eqReflN .zero) _
 · apply allIntroN (G:=[])
   apply introImp
   have q:Typed [hasPred n r] (.eq (.succ (.atN 0)) (.succ (.atN 0))):=closedHyp (eqReflN (.succ (.atN 0))) _
   have e:Typed [hasPred n r] (.exN (.eq (.succ (.atN 1)) (.succ (.atN 0)))):=
     exIntroN (a:=.eq (.succ (.atN 1)) (.succ (.atN 0))) (.atN 0) q
   exact orIntroR (.eq (.succ (.atN 0)) .zero) e

def predCases (t:N n):Typed G (.or (.eq t .zero) (.exN (.eq t.num (.succ (.atN 0))))) :=by
 have p:=allElimN (everyPred n r) t
 exact closedHyp p G

#print axioms eqTrans
#print axioms inductionN
#print axioms everyPred
end
end ArithmeticCalculusL2
