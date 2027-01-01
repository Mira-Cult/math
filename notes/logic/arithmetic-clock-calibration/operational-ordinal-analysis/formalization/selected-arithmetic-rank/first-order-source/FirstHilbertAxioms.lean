import FirstTyped

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace ArithmeticCalculusL2
open Scoped Z3Source
namespace Scoped
variable {n r:Nat}{a b:F n r}
@[simp] theorem flatEq (x y:N n):(.eq x y:F n r).flat:=rfl
@[simp] theorem flatBit (x:N n)(X:Fin r):(.bit x X:F n r).flat:=rfl
@[simp] theorem flatBot : (F.bot:F n r).flat:=rfl
@[simp] theorem flatNeg : (F.neg a).flat↔a.flat:=Iff.rfl
@[simp] theorem flatImp : (F.imp a b).flat↔a.flat∧b.flat:=by simp [F.flat,F.raw,arith,Bool.and_eq_true]
@[simp] theorem flatAnd : (F.and a b).flat↔a.flat∧b.flat:=by simp [F.flat,F.raw,arith,Bool.and_eq_true]
@[simp] theorem flatOr : (F.or a b).flat↔a.flat∧b.flat:=by simp [F.flat,F.raw,arith,Bool.and_eq_true]
@[simp] theorem flatAllN (a:F (n+1) r):(F.allN a).flat↔a.flat:=Iff.rfl
@[simp] theorem flatExN (a:F (n+1) r):(F.exN a).flat↔a.flat:=Iff.rfl
@[simp] theorem flatNum (a:F n r):a.num.flat↔a.flat:=a.flatRun _ _
@[simp] theorem flatSub (a:F (n+1) r)(w:N n):(a.sub w).flat↔a.flat:=a.flatRun _ _
end Scoped
variable {n r:Nat}{G:List (F n r)}{a b c:F n r}
@[simp] theorem firstCastTyped (e:a=b)(p:Typed G a):
 FirstTyped (e ▸ p : Typed G b)↔FirstTyped p:=by subst b;rfl
@[simp] theorem firstK1 (a b:F n r):FirstTyped (k1 a b):=by simp [k1]
@[simp] theorem firstK2 (ha:a.flat)(hb:b.flat)(hc:c.flat):FirstTyped (k2 a b c):=by
 simp [k2,ha,hb,hc]
@[simp] theorem firstK3 (ha:a.flat)(hb:b.flat):FirstTyped (k3 a b):=by
 simp [k3,ha,hb]
theorem firstAllOpenN {a:F (n+1) r}{G:List (F (n+1) r)}(p:Typed G (F.allN a).num):
 FirstTyped (allOpenN p)↔a.flat∧FirstTyped p:=by
 unfold allOpenN
 rw [firstCastTyped,firstAllElimN,F.flatRun]
theorem firstAllDistN {a b:F (n+1) r}(ha:a.flat)(hb:b.flat):FirstTyped (allDistN a b):=by
 simp [allDistN,firstAllOpenN,ha,hb]
theorem firstAllVacuousN (a:F n r):FirstTyped (allVacuousN a):=by simp [allVacuousN]
theorem firstAllUseN {a:F (n+1) r}(ha:a.flat)(t:N n):FirstTyped (allUseN a t):=by
 simp [allUseN,ha]
@[simp] theorem firstEqReflN (x:N n):FirstTyped (eqReflN (r:=r) x):=trivial
theorem firstEqSubstN {a:F (n+1) r}(ha:a.flat)(x y:N n):FirstTyped (eqSubstN a x y):=by
 unfold eqSubstN
 simp only [firstIntroImp]
 -- The annotation casts do not change the underlying equality axiom.
 let p:=Checked.eqSubst [n,r] .nat (.num x.raw) (.num y.raw) a.raw rfl (x.has _) (y.has _) a.wf
 have hg:([(.eq x y:F n r).raw,(a.sub x).raw]:List Fm)=[.eq .nat (.num x.raw) (.num y.raw),a.raw.subst .nat 0 (.num x.raw)]:=by rw [F.rawSub];rfl
 have hd:[(a.sub y).raw]=[a.raw.subst .nat 0 (.num y.raw)]:=by rw [F.rawSub]
 have eR:Checked [n,r] [Fm.eq .nat (.num x.raw) (.num y.raw),a.raw.subst .nat 0 (.num x.raw)] [a.raw.subst .nat 0 (.num y.raw)] =
    Checked [n,r] [(.eq x y:F n r).raw,a.raw.subst .nat 0 (.num x.raw)] [(a.sub y).raw]:=congrArg (fun l=>Checked [n,r] [(.eq x y:F n r).raw,a.raw.subst .nat 0 (.num x.raw)] l) hd.symm
 have eL:Checked [n,r] [(.eq x y:F n r).raw,a.raw.subst .nat 0 (.num x.raw)] [(a.sub y).raw]=
    Checked [n,r] [(.eq x y:F n r).raw,(a.sub x).raw] [(a.sub y).raw]:=congrArg (fun l=>Checked [n,r] l [(a.sub y).raw]) hg.symm
 change FirstOnly (Checked.moveL 1 rfl (cast eL (cast eR p))).proof
 rw [Checked.firstMoveL,Checked.castProofLeft hg.symm,Checked.castProofRight hd.symm]
 exact ha
@[simp] theorem firstPa1 (t:N n):FirstTyped (pa1 (r:=r) t):=by simp [pa1,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]
@[simp] theorem firstPa3 (t:N n):FirstTyped (pa3 (r:=r) t):=by simp [pa3,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]
@[simp] theorem firstPa5 (t:N n):FirstTyped (pa5 (r:=r) t):=by simp [pa5,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]
theorem firstPa2 (t u:N n):FirstTyped (pa2 (r:=r) t u):=by
 let b0:F (n+2) r:=F.imp (.eq (.succ (.atN 1)) (.succ (.atN 0))) (.eq (.atN 1) (.atN 0))
 let b1:F (n+1) r:=F.imp (.eq (.succ t.num) (.succ (.atN 0))) (.eq t.num (.atN 0))
 let target:F n r:=F.imp (.eq (.succ t) (.succ u)) (.eq t u)
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN b0)):=Checked.pa [n,r] .succInj rfl
 let p:Typed [] (.allN b1):=allElimN q t
 let v:=allElimN p u
 have eF:b1.sub u=target:=by simp [b1,target,F.sub,F.run,N.run,N.drop]
 have eD:[(b1.sub u).raw]=[target.raw]:=congrArg (fun k: F n r=>[k.raw]) eF
 have ee:Checked [n,r] [] [(b1.sub u).raw]=Checked [n,r] [] [target.raw]:=congrArg (fun l=>Checked [n,r] [] l) eD
 change FirstOnly (cast ee v).proof
 rw [Checked.castProofRight eD]
 change FirstTyped v
 simp [v,p,q,b0,b1,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]

theorem firstPa4 (t u:N n):FirstTyped (pa4 (r:=r) t u):=by
 let b0:F (n+2) r:=F.eq (.add (.atN 1) (.succ (.atN 0))) (.succ (.add (.atN 1) (.atN 0)))
 let b1:F (n+1) r:=F.eq (.add t.num (.succ (.atN 0))) (.succ (.add t.num (.atN 0)))
 let target:F n r:=F.eq (.add t (.succ u)) (.succ (.add t u))
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN b0)):=Checked.pa [n,r] .addSucc rfl
 let p:Typed [] (.allN b1):=allElimN q t
 let v:=allElimN p u
 have eF:b1.sub u=target:=by simp [b1,target,F.sub,F.run,N.run,N.drop]
 have eD:[(b1.sub u).raw]=[target.raw]:=congrArg (fun k: F n r=>[k.raw]) eF
 have ee:Checked [n,r] [] [(b1.sub u).raw]=Checked [n,r] [] [target.raw]:=congrArg (fun l=>Checked [n,r] [] l) eD
 change FirstOnly (cast ee v).proof
 rw [Checked.castProofRight eD]
 change FirstTyped v
 simp [v,p,q,b0,b1,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]

theorem firstPa6 (t u:N n):FirstTyped (pa6 (r:=r) t u):=by
 let b0:F (n+2) r:=F.eq (.mul (.atN 1) (.succ (.atN 0))) (.add (.mul (.atN 1) (.atN 0)) (.atN 1))
 let b1:F (n+1) r:=F.eq (.mul t.num (.succ (.atN 0))) (.add (.mul t.num (.atN 0)) t.num)
 let target:F n r:=F.eq (.mul t (.succ u)) (.add (.mul t u) t)
 let q:Typed (n:=n) (r:=r) [] (.allN (.allN b0)):=Checked.pa [n,r] .mulSucc rfl
 let p:Typed [] (.allN b1):=allElimN q t
 let v:=allElimN p u
 have eF:b1.sub u=target:=by simp [b1,target,F.sub,F.run,N.run,N.drop]
 have eD:[(b1.sub u).raw]=[target.raw]:=congrArg (fun k: F n r=>[k.raw]) eF
 have ee:Checked [n,r] [] [(b1.sub u).raw]=Checked [n,r] [] [target.raw]:=congrArg (fun l=>Checked [n,r] [] l) eD
 change FirstOnly (cast ee v).proof
 rw [Checked.castProofRight eD]
 change FirstTyped v
 simp [v,p,q,b0,b1,FirstTyped,Checked.firstPA,F.flat,F.raw,arith,Fm.eqN]

theorem firstInductionN (a:F (n+1) r)(h:a.flat):FirstTyped (inductionN a h):=by
 let P:=Fm.imp (a.raw.subst .nat 0 (.num .zero))
    (.imp (.all .nat (.imp a.raw (nextBody a).raw)) (.all .nat a.raw))
 let Q:=Fm.imp (a.sub .zero).raw
    (.imp (.all .nat (.imp a.raw (nextBody a).raw)) (.all .nat a.raw))
 have e1:[indFormula a.raw]=[P]:=by simp [indFormula,P,nextBodyRaw]
 have e2:[P]=[Q]:=by simp [P,Q,F.rawSub,N.raw]
 have c1:Checked [n,r] [] [indFormula a.raw]=Checked [n,r] [] [P]:=congrArg (fun l=>Checked [n,r] [] l) e1
 have c2:Checked [n,r] [] [P]=Checked [n,r] [] [Q]:=congrArg (fun l=>Checked [n,r] [] l) e2
 change FirstOnly (cast c2 (cast c1 (Checked.induction [n,r] a.raw rfl a.wf h))).proof
 rw [Checked.castProofRight e2,Checked.castProofRight e1]
 exact h

#print axioms firstAllDistN
#print axioms firstEqSubstN
#print axioms firstInductionN
end ArithmeticCalculusL2
