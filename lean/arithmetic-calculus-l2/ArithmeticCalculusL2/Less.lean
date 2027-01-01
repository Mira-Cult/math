import ArithmeticCalculusL2.ArithmeticLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped Named
noncomputable section
variable {n r:Nat}{G:List (F n r)}{a b:F n r}
def lessIntro {a b:N n}(w:N n)(p:Typed G (.eq (.add a (.succ w)) b)):Typed G (less a b):=by
 unfold less
 apply exIntroN w
 simpa [F.sub,F.run,N.run,N.drop] using p

theorem lessNum (a b:N n):(less (r:=r) a b).num=less a.num b.num:=by
 exact lessRun a b shift id

def lessZero (a:N n):Typed (r:=r) [] (.neg (less a .zero)):=by
 apply negIntro
 apply absurdBot
 apply exElimN (a:=.eq (.add a.num (.succ (.atN 0))) .zero) (assumption (.head _))
 let H:List (F (n+1) r):=.eq (.add a.num (.succ (.atN 0))) .zero::[less a .zero].map F.num
 have h:Typed H (.eq (.add a.num (.succ (.atN 0))) .zero):=assumption (.head _)
 have p:Typed H (.eq (.add a.num (.succ (.atN 0))) (.succ (.add a.num (.atN 0)))):=closedHyp (pa4 a.num (.atN 0)) _
 have v:=eqTrans (eqSymm p) h
 exact contrad v (closedHyp (pa1 (.add a.num (.atN 0))) _) .bot

def compareStepProof (a b w:N n):
 Typed (r:=r) [] (.imp (.eq (.add a w) b) (.or (less a b) (.eq a b))):=by
 apply introImp
 let G:List (F n r):=[.eq (.add a w) b]
 have h:Typed G (.eq (.add a w) b):=assumption (.head _)
 apply orElim (predCases w)
 · let H:List (F n r):=.eq w .zero::G
   have hw:Typed H (.eq w .zero):=assumption (.head _)
   have p:=eqTrans (eqSymm (closedHyp (pa3 a) H)) (eqTrans (eqSymm (addCongRight a hw)) (weaken h))
   exact orIntroR (less a b) p
 · let J:List (F n r):=.exN (.eq w.num (.succ (.atN 0)))::G
   apply exElimN (a:=.eq w.num (.succ (.atN 0))) (assumption (G:=J) (.head _))
   let H:List (F (n+1) r):=.eq w.num (.succ (.atN 0))::J.map F.num
   have hw:Typed H (.eq w.num (.succ (.atN 0))):=assumption (.head _)
   have hs:Typed H (.eq (.add a.num w.num) b.num):=assumption (.tail _ (.tail _ (.head _)))
   have p:=eqTrans (eqSymm (addCongRight a.num hw)) hs
   have d:Typed H (.or (less a.num b.num) (.eq a.num b.num)):=orIntroL (lessIntro (.atN 0) p) _
   have e:(F.or (less a b : F n r) (.eq a b)).num=.or (less a.num b.num) (.eq a.num b.num):=by
     change F.or (less a b).num (.eq a.num b.num)=_
     rw [lessNum]
   exact e.symm ▸ d

def compareStep (a b w:N n)(h:Typed G (.eq (.add a w) b)):
 Typed G (.or (less a b) (.eq a b)):=applyImp (closedHyp (compareStepProof a b w) G) h

def lessSuccForward (a b:N n):Typed (r:=r) [] (.imp (less a (.succ b)) (.or (less a b) (.eq a b))) := by
 apply introImp
 apply exElimN (a:=.eq (.add a.num (.succ (.atN 0))) (.succ b.num)) (assumption (.head _))
 let H:List (F (n+1) r):=.eq (.add a.num (.succ (.atN 0))) (.succ b.num)::[less a (.succ b)].map F.num
 have h:Typed H (.eq (.add a.num (.succ (.atN 0))) (.succ b.num)):=assumption (.head _)
 have p:Typed H (.eq (.add a.num (.succ (.atN 0))) (.succ (.add a.num (.atN 0)))):=closedHyp (pa4 a.num (.atN 0)) _
 have z:=applyImp (closedHyp (pa2 (.add a.num (.atN 0)) b.num) H) (eqTrans (eqSymm p) h)
 have q:=compareStep a.num b.num (.atN 0) z
 have e:(F.or (less a b : F n r) (.eq a b)).num=.or (less a.num b.num) (.eq a.num b.num):=by
   change F.or (less a b).num (.eq a.num b.num)=_
   rw [lessNum]
 exact e.symm ▸ q

def lessSuccBackward (a b:N n):Typed (r:=r) [] (.imp (.or (less a b) (.eq a b)) (less a (.succ b))) := by
 apply introImp
 apply orElim (assumption (.head _))
 · apply exElimN (a:=.eq (.add a.num (.succ (.atN 0))) b.num) (assumption (.head _))
   let H:List (F (n+1) r):=.eq (.add a.num (.succ (.atN 0))) b.num::
     [less a b,.or (less a b) (.eq a b)].map F.num
   have old:Typed H (.eq (.add a.num (.succ (.atN 0))) b.num):=assumption (.head _)
   have p:=eqTrans (closedHyp (pa4 a.num (.succ (.atN 0))) H) (succCong old)
   have q:=lessIntro (.succ (.atN 0)) p
   have e:(less (r:=r) a (.succ b)).num=less a.num (.succ b.num):=lessNum a (.succ b)
   exact e.symm ▸ q
 · let H:List (F n r):=.eq a b::[.or (less a b) (.eq a b)]
   have h:Typed H (.eq a b):=assumption (.head _)
   have p:=eqTrans (closedHyp (pa4 a .zero) H) (succCong (closedHyp (pa3 a) H))
   exact lessIntro .zero (eqTrans p (succCong h))

def negativeOr (p:Typed G (.or a b)):Typed G (.imp (.neg a) b):=by
 apply introImp
 apply orElim (weaken p)
 · exact contrad (assumption (.head _)) (assumption (.tail _ (.head _))) b
 · exact assumption (.head _)
def negativeOrBack (p:Typed G (.imp (.neg a) b)):Typed G (.or a b):=by
 apply contra
 let H:List (F n r):=.neg (.or a b)::G
 have na:Typed H (.neg a):=by
   apply negIntro
   exact absurd (orIntroL (assumption (.head _)) b) (assumption (.tail _ (.head _)))
 have hb:=applyImp (weaken p) na
 exact absurd (orIntroR a hb) (assumption (.head _))

def lessSucc (a b:N n):Typed (r:=r) [] (.neg (.imp
   (.imp (less a (.succ b)) (.imp (.neg (less a b)) (.eq a b)))
   (.neg (.imp (.imp (.neg (less a b)) (.eq a b)) (less a (.succ b)))))):=by
 apply andNegative
 apply andIntro
 · apply introImp
   exact negativeOr (applyImp (closedHyp (lessSuccForward a b) _) (assumption (.head _)))
 · apply introImp
   exact applyImp (closedHyp (lessSuccBackward a b) _) (negativeOrBack (assumption (.head _)))

#print axioms lessZero
#print axioms compareStep
#print axioms lessSucc
end
end ArithmeticCalculusL2
