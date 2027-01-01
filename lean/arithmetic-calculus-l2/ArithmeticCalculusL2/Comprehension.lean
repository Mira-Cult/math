import ArithmeticCalculusL2.Less
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped Z3Source
noncomputable section
variable {n r:Nat}

def compBody (a:F (n+1) r):F n (r+1):=
 .allN (.and (.imp (.bit (.atN 0) 0) a.real) (.imp a.real (.bit (.atN 0) 0)))
def compNegativeBody (a:F (n+1) r):F n (r+1):=
 .allN (.neg (.imp (.imp (.bit (.atN 0) 0) a.real) (.neg (.imp a.real (.bit (.atN 0) 0)))))

def originalComp (a:F (n+1) r)(h:a.flat):Typed [] (.exR (compBody a)):=by
 unfold Typed compBody
 change Checked [n,r] [] [.ex .real (.all .nat (.and (.imp (Fm.memN (.var 0) 0) a.real.raw) (.imp a.real.raw (Fm.memN (.var 0) 0))))]
 rw [F.rawReal]
 exact Checked.comprehension [n,r] a.raw rfl a.wf h

def compNegative (a:F (n+1) r)(h:a.flat):Typed [] (.neg (.allR (.neg (compNegativeBody a)))):=by
 apply negIntro
 apply absurdBot
 apply exElimR (a:=compBody a) (weaken (originalComp a h))
 let H:List (F n (r+1)):=compBody a::[.allR (.neg (compNegativeBody a))].map F.real
 have hv:Typed H (compNegativeBody a):=by
   apply allIntroN (G:=H)
   exact andNegative (allOpenN (a:=.and (.imp (.bit (.atN 0) 0) a.real) (.imp a.real (.bit (.atN 0) 0))) (assumption (.head _)))
 have hn:Typed H (.neg (compNegativeBody a)):=allOpenR (assumption (.tail _ (.head _)))
 exact contrad hv hn .bot

end
namespace Named
open PALogic.Spec.PA (Term)
open L2Logic.L2
variable {n r:Nat}

theorem numRunNext (ρ:Nat→N n)(x:Nat):
 (fun y=>(numUp ρ x y).run (Fin.cases (.succ (.atN 0)) (fun i=>.atN i.succ)))=
 putName (numUp ρ x) x (.succ (.atN 0)):=by
 funext y
 by_cases h:y=x
 · simp [putName,numUp,h,N.run]
 · simp only [putName,numUp,ite_eq_right h]
   change ((ρ y).run shift).run _=(ρ y).run shift
   rw [N.chain]
   congr 1

theorem nextTranslated (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x:Nat)
 (h:SafeSubst0 x (.succ (.var x)) p):
 formula (numUp ρ x) σ (p.subst0 x (.succ (.var x)))=nextBody (formula (numUp ρ x) σ p):=by
 rw [formulaSubN _ _ _ _ _ h,nextBody,formulaRun,numRunNext]
 have k:number (numUp ρ x) (.succ (.var x))=.succ (.atN 0):=by simp [number,numUp,putName]
 rw [k]
 rfl

theorem indTranslated (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x:Nat)
 (h0:SafeSubst0 x .zero p)(hs:SafeSubst0 x (.succ (.var x)) p):
 formula ρ σ (inductionAx x p)=
 .imp ((formula (numUp ρ x) σ p).sub .zero)
  (.imp (.allN (.imp (formula (numUp ρ x) σ p) (nextBody (formula (numUp ρ x) σ p))))
    (.allN (formula (numUp ρ x) σ p))) := by
 simp only [inductionAx, formula]
 rw [formulaSubN _ _ _ _ _ h0,subBodyN,nextTranslated _ _ _ _ hs]
 rfl

theorem compRealFresh (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(X:Nat)(h:X∉p.freeSetVars):
 formula ρ (setUp σ X) p=(formula ρ σ p).real:=by
 rw [F.real,formulaRun]
 apply formulaCong _ (fun x _=>(N.ident _).symm)
 intro Y hy;unfold setUp putName
 have hne:Y≠X:=fun e=>h (e ▸ hy)
 simp [hne]

theorem compTranslated (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x X:Nat)(h:X∉p.freeSetVars):
 formula ρ σ (L2Logic.CodedOmega.arithCA x X p)=
 .neg (.allR (.neg (compNegativeBody (formula (numUp ρ x) σ p)))) := by
 simp only [L2Logic.CodedOmega.arithCA,Form.ex1,Form.iff,Form.and,formula,compNegativeBody,number]
 rw [compRealFresh _ _ _ _ h]
 simp [numUp,setUp,putName]

#print axioms indTranslated
#print axioms compTranslated
end Named
end ArithmeticCalculusL2
