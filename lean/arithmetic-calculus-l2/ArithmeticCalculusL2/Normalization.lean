import ArithmeticCalculusL2.LexicalSyntax

/-! Primitive Stock connectives versus L2's negative encodings. All
conversions produce checked derivation data under arithmetic gating. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ArithmeticCalculusL2
open Scoped
noncomputable section
variable {n r:Nat}{G:List (F n r)}{a b:F n r}

def negativeAndBack (p:Typed G (.neg (.imp a (.neg b)))):Typed G (.and a b):=by
 apply andIntro
 · apply contra
   let H:List (F n r):=.neg a::G
   have k:Typed H (.imp a (.neg b)):=introImp (contrad (assumption (.head _)) (assumption (.tail _ (.head _))) _)
   exact absurd k (weaken p)
 · apply contra
   let H:List (F n r):=.neg b::G
   have k:Typed H (.imp a (.neg b)):=introImp (assumption (.tail _ (.head _)))
   exact absurd k (weaken p)

theorem openSubN (a:F (n+1) r):(a.run (up shift) id).sub (.atN 0)=a:=by
 rw [F.sub,F.chain]
 have h:thenN (up shift) (put (.atN (0:Fin (n+1))))=N.atN:=by
   funext i;cases i using Fin.cases <;> rfl
 rw [h];exact a.ident

theorem openSubR (a:F n (r+1)):(a.run N.atN (liftS Fin.succ)).sel 0=a:=by
 rw [F.sel,F.chain,idThen]
 have h:useSet (0:Fin (r+1)) ∘ liftS Fin.succ=id:=by
   funext i;cases i using Fin.cases <;> rfl
 rw [h];exact a.ident

def exOpenN {H:List (F (n+1) r)}{a:F (n+1) r}(p:Typed H a):Typed H (F.exN a).num:=by
 apply exIntroN (.atN 0)
 rwa [openSubN]
def exOpenR {H:List (F n (r+1))}{a:F n (r+1)}(p:Typed H a):Typed H (F.exR a).real:=by
 apply exIntroR (0:Fin (r+1))
 rwa [openSubR]

def exNegN {a:F (n+1) r}(p:Typed G (.exN a)):Typed G (.neg (.allN (.neg a))):=by
 apply negIntro
 apply absurdBot
 apply exElimN (a:=a) (weaken p)
 let H:List (F (n+1) r):=a::(.allN (.neg a)::G).map F.num
 have h:Typed H a:=assumption (.head _)
 have hn:Typed H (F.allN (.neg a)).num:=assumption (.tail _ (.head _))
 exact contrad h (allOpenN hn) .bot
def exNegR {a:F n (r+1)}(p:Typed G (.exR a)):Typed G (.neg (.allR (.neg a))):=by
 apply negIntro
 apply absurdBot
 apply exElimR (a:=a) (weaken p)
 let H:List (F n (r+1)):=a::(.allR (.neg a)::G).map F.real
 have h:Typed H a:=assumption (.head _)
 have hn:Typed H (F.allR (.neg a)).real:=assumption (.tail _ (.head _))
 exact contrad h (allOpenR hn) .bot

def exNegBackN {a:F (n+1) r}(p:Typed G (.neg (.allN (.neg a)))):Typed G (.exN a):=by
 apply contra
 let H:List (F n r):=.neg (.exN a)::G
 have all:Typed H (.allN (.neg a)):=by
   apply allIntroN
   apply negIntro
   let K:List (F (n+1) r):=a::H.map F.num
   have h:Typed K a:=assumption (.head _)
   have hn:Typed K (.neg (F.exN a).num):=assumption (.tail _ (.head _))
   exact absurd (exOpenN h) hn
 exact absurd all (weaken p)
def exNegBackR {a:F n (r+1)}(p:Typed G (.neg (.allR (.neg a)))):Typed G (.exR a):=by
 apply contra
 let H:List (F n r):=.neg (.exR a)::G
 have all:Typed H (.allR (.neg a)):=by
   apply allIntroR
   apply negIntro
   let K:List (F n (r+1)):=a::H.map F.real
   have h:Typed K a:=assumption (.head _)
   have hn:Typed K (.neg (F.exR a).real):=assumption (.tail _ (.head _))
   exact absurd (exOpenR h) hn
 exact absurd all (weaken p)

end
namespace Scoped
def F.normalize : {n r:Nat}→F n r→F n r
 | _,_,.bot=>.neg (.eq .zero .zero)
 | _,_,.eq a b=>.eq a b
 | _,_,.same a b=>.same a b
 | _,_,.bit a b=>.bit a b
 | _,_,.neg a=>.neg a.normalize
 | _,_,.imp a b=>.imp a.normalize b.normalize
 | _,_,.and a b=>.neg (.imp a.normalize (.neg b.normalize))
 | _,_,.or a b=>.imp (.neg a.normalize) b.normalize
 | _,_,.allN a=>.allN a.normalize
 | _,_,.allR a=>.allR a.normalize
 | _,_,.exN a=>.neg (.allN (.neg a.normalize))
 | _,_,.exR a=>.neg (.allR (.neg a.normalize))

theorem F.normalizeRun {n r m s:Nat}(a:F n r)(h:Num n m)(f:Sets r s):
 (a.run h f).normalize=a.normalize.run h f:=by
 induction a generalizing m s <;> simp only [F.normalize,F.run,N.run, *]
end Scoped

noncomputable section
variable {n r:Nat}{G:List (F n r)}
abbrev Equivalent {n r:Nat}(a b:F n r):Type:=
 Typed [] (.imp a b) × Typed [] (.imp b a)

def eqvId (a:F n r):Equivalent a a:=⟨introImp (assumption (.head _)),introImp (assumption (.head _))⟩
def eqvSym {a b:F n r}(e:Equivalent a b):Equivalent b a:=⟨e.2,e.1⟩
def eqvTrans {a b c:F n r}(e:Equivalent a b)(f:Equivalent b c):Equivalent a c:=by
 constructor
 · apply introImp
   exact applyImp (closedHyp f.1 _) (applyImp (closedHyp e.1 _) (assumption (.head _)))
 · apply introImp
   exact applyImp (closedHyp e.2 _) (applyImp (closedHyp f.2 _) (assumption (.head _)))
def eqvApply {a b:F n r}(e:Equivalent a b)(p:Typed G a):Typed G b:=
 applyImp (closedHyp e.1 _) p
def eqvNeg {a b:F n r}(e:Equivalent a b):Equivalent (.neg a) (.neg b):=by
 constructor
 · apply introImp;apply negIntro
   exact absurd (applyImp (closedHyp e.2 _) (assumption (.head _))) (assumption (.tail _ (.head _)))
 · apply introImp;apply negIntro
   exact absurd (applyImp (closedHyp e.1 _) (assumption (.head _))) (assumption (.tail _ (.head _)))
def eqvImp {a b c d:F n r}(e:Equivalent a b)(f:Equivalent c d):Equivalent (.imp a c) (.imp b d):=by
 constructor
 · apply introImp;apply introImp
   exact applyImp (closedHyp f.1 _) (applyImp (assumption (.tail _ (.head _))) (applyImp (closedHyp e.2 _) (assumption (.head _))))
 · apply introImp;apply introImp
   exact applyImp (closedHyp f.2 _) (applyImp (assumption (.tail _ (.head _))) (applyImp (closedHyp e.1 _) (assumption (.head _))))
def eqvAnd {a b c d:F n r}(e:Equivalent a b)(f:Equivalent c d):Equivalent (.and a c) (.and b d):=by
 constructor
 · apply introImp
   exact andIntro (eqvApply e (andLeft (assumption (.head _)))) (eqvApply f (andRight (assumption (.head _))))
 · apply introImp
   exact andIntro (eqvApply (eqvSym e) (andLeft (assumption (.head _)))) (eqvApply (eqvSym f) (andRight (assumption (.head _))))
def eqvOr {a b c d:F n r}(e:Equivalent a b)(f:Equivalent c d):Equivalent (.or a c) (.or b d):=by
 constructor
 · apply introImp
   apply orElim (assumption (.head _))
   · exact orIntroL (eqvApply e (assumption (.head _))) _
   · exact orIntroR _ (eqvApply f (assumption (.head _)))
 · apply introImp
   apply orElim (assumption (.head _))
   · exact orIntroL (eqvApply (eqvSym e) (assumption (.head _))) _
   · exact orIntroR _ (eqvApply (eqvSym f) (assumption (.head _)))
def eqvAllN {a b:F (n+1) r}(e:Equivalent a b):Equivalent (.allN a) (.allN b):=by
 constructor
 · apply introImp;apply allIntroN
   exact eqvApply e (allOpenN (assumption (.head _)))
 · apply introImp;apply allIntroN
   exact eqvApply (eqvSym e) (allOpenN (assumption (.head _)))
def eqvAllR {a b:F n (r+1)}(e:Equivalent a b):Equivalent (.allR a) (.allR b):=by
 constructor
 · apply introImp;apply allIntroR
   exact eqvApply e (allOpenR (assumption (.head _)))
 · apply introImp;apply allIntroR
   exact eqvApply (eqvSym e) (allOpenR (assumption (.head _)))
def eqvExN {a b:F (n+1) r}(e:Equivalent a b):Equivalent (.exN a) (.exN b):=by
 constructor
 · apply introImp
   apply exElimN (assumption (.head _))
   exact exOpenN (eqvApply e (assumption (.head _)))
 · apply introImp
   apply exElimN (assumption (.head _))
   exact exOpenN (eqvApply (eqvSym e) (assumption (.head _)))
def eqvExR {a b:F n (r+1)}(e:Equivalent a b):Equivalent (.exR a) (.exR b):=by
 constructor
 · apply introImp
   apply exElimR (assumption (.head _))
   exact exOpenR (eqvApply e (assumption (.head _)))
 · apply introImp
   apply exElimR (assumption (.head _))
   exact exOpenR (eqvApply (eqvSym e) (assumption (.head _)))

def normalizeEquivalent : {n r:Nat}→(a:F n r)→Equivalent a a.normalize
 | _,_,.bot=>⟨introImp (contrad (closedHyp (eqReflN .zero) _) (falseElim (absurdBot (assumption (.head _))) _) _),
   introImp (contrad (closedHyp (eqReflN .zero) _) (assumption (.head _)) _)⟩
 | _,_,.eq _ _=>eqvId _
 | _,_,.same _ _=>eqvId _
 | _,_,.bit _ _=>eqvId _
 | _,_,.neg a=>eqvNeg (normalizeEquivalent a)
 | _,_,.imp a b=>eqvImp (normalizeEquivalent a) (normalizeEquivalent b)
 | _,_,.and a b=>eqvTrans (eqvAnd (normalizeEquivalent a) (normalizeEquivalent b))
   ⟨introImp (andNegative (assumption (.head _))),introImp (negativeAndBack (assumption (.head _)))⟩
 | _,_,.or a b=>eqvTrans (eqvOr (normalizeEquivalent a) (normalizeEquivalent b))
   ⟨introImp (negativeOr (assumption (.head _))),introImp (negativeOrBack (assumption (.head _)))⟩
 | _,_,.allN a=>eqvAllN (normalizeEquivalent a)
 | _,_,.allR a=>eqvAllR (normalizeEquivalent a)
 | _,_,.exN a=>eqvTrans (eqvExN (normalizeEquivalent a))
   ⟨introImp (exNegN (assumption (.head _))),introImp (exNegBackN (assumption (.head _)))⟩
 | _,_,.exR a=>eqvTrans (eqvExR (normalizeEquivalent a))
   ⟨introImp (exNegR (assumption (.head _))),introImp (exNegBackR (assumption (.head _)))⟩

#print axioms normalizeEquivalent
end
end ArithmeticCalculusL2
