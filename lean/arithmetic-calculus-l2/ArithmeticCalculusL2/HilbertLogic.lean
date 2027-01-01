import ArithmeticCalculusL2.TypedLogic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped Z3Source
noncomputable section
variable {n r:Nat}
def allOpenN {G:List (F (n+1) r)} {a:F (n+1) r}
 (p:Typed G (F.allN a).num):Typed G a:=by
 have q:=allElimN (a:=a.run (up shift) id) p (.atN 0)
 have e:(a.run (up shift) id).sub (.atN 0)=a:=by
   rw [F.sub,F.chain]
   have h:thenN (up shift) (put (.atN (0:Fin (n+1))))=N.atN:=by
     funext i;cases i using Fin.cases <;> rfl
   rw [h];exact a.ident
 exact e ▸ q
def allOpenR {G:List (F n (r+1))} {a:F n (r+1)}
 (p:Typed G (F.allR a).real):Typed G a:=by
 have q:=allElimR (a:=a.run N.atN (liftS Fin.succ)) p 0
 have e:(a.run N.atN (liftS Fin.succ)).sel 0=a:=by
   rw [F.sel,F.chain,idThen]
   have h:useSet (0:Fin (r+1)) ∘ liftS Fin.succ=id:=by
     funext i;cases i using Fin.cases <;> rfl
   rw [h];exact a.ident
 exact e ▸ q
def allDistN (a b:F (n+1) r):Typed [] (.imp (.allN (.imp a b)) (.imp (.allN a) (.allN b))):=by
 apply introImp;apply introImp;apply allIntroN
 exact applyImp (allOpenN (assumption (.tail _ (.head _)))) (allOpenN (assumption (.head _)))
def allDistR (a b:F n (r+1)):Typed [] (.imp (.allR (.imp a b)) (.imp (.allR a) (.allR b))):=by
 apply introImp;apply introImp;apply allIntroR
 exact applyImp (allOpenR (assumption (.tail _ (.head _)))) (allOpenR (assumption (.head _)))
def allVacuousN (a:F n r):Typed [] (.imp a (.allN a.num)):=introImp (allIntroN (assumption (.head _)))
def allVacuousR (a:F n r):Typed [] (.imp a (.allR a.real)):=introImp (allIntroR (assumption (.head _)))
def allUseN (a:F (n+1) r)(t:N n):Typed [] (.imp (.allN a) (a.sub t)):=introImp (allElimN (assumption (.head _)) t)
def allUseR (a:F n (r+1))(X:Fin r):Typed [] (.imp (.allR a) (a.sel X)):=introImp (allElimR (assumption (.head _)) X)
def eqReflN (x:N n):Typed (r:=r) [] (.eq x x):=Checked.eqRefl [n,r] .nat (.num x.raw) rfl (x.has _)
def eqSubstN (a:F (n+1) r)(x y:N n):Typed [] (.imp (.eq x y) (.imp (a.sub x) (a.sub y))):=by
 apply introImp;apply introImp
 have p:=Checked.eqSubst [n,r] .nat (.num x.raw) (.num y.raw) a.raw rfl (x.has _) (y.has _) a.wf
 have q:Checked [n,r] [(.eq x y : F n r).raw,(a.sub x).raw] [(a.sub y).raw]:=by
   rw [F.rawSub,F.rawSub];exact p
 exact Checked.moveL 1 rfl q
def pa1 (t:N n):Typed (r:=r) [] (.neg (.eq (.succ t) .zero)):=by
 let q:Typed (n:=n) (r:=r) [] (.allN (.neg (.eq (.succ (.atN 0)) .zero))):=Checked.pa [n,r] .succNeZero rfl
 exact allElimN q t
def pa2 (t u:N n):Typed (r:=r) [] (.imp (.eq (.succ t) (.succ u)) (.eq t u)):=by
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN (.imp (.eq (.succ (.atN 1)) (.succ (.atN 0))) (.eq (.atN 1) (.atN 0))))):=Checked.pa [n,r] .succInj rfl
 let p:Typed (r:=r) [] (.allN (.imp (.eq (.succ t.num) (.succ (.atN 0))) (.eq t.num (.atN 0)))):=allElimN q t
 simpa [F.sub,F.run,N.run,N.drop] using allElimN p u
def pa3 (t:N n):Typed (r:=r) [] (.eq (.add t .zero) t):=by
 let q:Typed (n:=n) (r:=r) [] (.allN (.eq (.add (.atN 0) .zero) (.atN 0))):=Checked.pa [n,r] .addZero rfl
 exact allElimN q t
def pa4 (t u:N n):Typed (r:=r) [] (.eq (.add t (.succ u)) (.succ (.add t u))) := by
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN (.eq (.add (.atN 1) (.succ (.atN 0))) (.succ (.add (.atN 1) (.atN 0)))))):=Checked.pa [n,r] .addSucc rfl
 let p:Typed (r:=r) [] (.allN (.eq (.add t.num (.succ (.atN 0))) (.succ (.add t.num (.atN 0))))):=allElimN q t
 simpa [F.sub,F.run,N.run,N.drop] using allElimN p u
def pa5 (t:N n):Typed (r:=r) [] (.eq (.mul t .zero) .zero):=by
 let q:Typed (n:=n) (r:=r) [] (.allN (.eq (.mul (.atN 0) .zero) .zero)):=Checked.pa [n,r] .mulZero rfl
 exact allElimN q t
def pa6 (t u:N n):Typed (r:=r) [] (.eq (.mul t (.succ u)) (.add (.mul t u) t)):=by
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN (.eq (.mul (.atN 1) (.succ (.atN 0))) (.add (.mul (.atN 1) (.atN 0)) (.atN 1))))):=Checked.pa [n,r] .mulSucc rfl
 let p:Typed (r:=r) [] (.allN (.eq (.mul t.num (.succ (.atN 0))) (.add (.mul t.num (.atN 0)) t.num))) := allElimN q t
 simpa [F.sub,F.run,N.run,N.drop] using allElimN p u
#print axioms allDistN
#print axioms eqSubstN
#print axioms pa6
end
end ArithmeticCalculusL2
