import FirstOnly

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace ArithmeticCalculusL2
open Scoped Z3Source
namespace Checked
variable {c:Ctx}{G D:List Fm}
@[simp] theorem firstAllL (a:Fm)(w:Tm)(h:c.allows .nat=true)(ha:a.wf (c.push .nat)=true)(hw:w.has c .nat=true)
    (p:Checked c (a.subst .nat 0 w::G) D):
    FirstOnly (allL .nat a w h ha hw p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAllR (a:Fm)(h:c.allows .nat=true)(ha:a.wf (c.push .nat)=true)(hs:(Z3Source.Seq.mk G D).wf c=true)
    (p:Checked (c.push .nat) (G.map (Fm.lift .nat 0)) (a::D.map (Fm.lift .nat 0))):
    FirstOnly (allR .nat a h ha hs p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstExR (a:Fm)(w:Tm)(h:c.allows .nat=true)(ha:a.wf (c.push .nat)=true)(hw:w.has c .nat=true)
    (p:Checked c G (a.subst .nat 0 w::D)):
    FirstOnly (exR .nat a w h ha hw p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstExL (a:Fm)(h:c.allows .nat=true)(ha:a.wf (c.push .nat)=true)(hs:(Z3Source.Seq.mk G D).wf c=true)
    (p:Checked (c.push .nat) (a::G.map (Fm.lift .nat 0)) (D.map (Fm.lift .nat 0))):
    FirstOnly (exL .nat a h ha hs p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstInduction (a:Fm)(h:c.allows .nat=true)(ha:a.wf (c.push .nat)=true)(hAr:arith a=true):
    FirstOnly (induction c a h ha hAr).proof:=hAr
@[simp] theorem firstEqRefl (x:Tm)(h:c.allows .nat=true)(hx:x.has c .nat=true):
    FirstOnly (eqRefl c .nat x h hx).proof:=trivial
@[simp] theorem firstEqSubst (a:Fm)(x y:Tm)(h:c.allows .nat=true)(hx:x.has c .nat=true)(hy:y.has c .nat=true)(ha:a.wf (c.push .nat)=true):
    FirstOnly (eqSubst c .nat x y a h hx hy ha).proof↔arith a=true:=Iff.rfl
@[simp] theorem firstPA (p:PAAxiom)(h:c.allows .nat=true):
    FirstOnly (pa c p h).proof:=trivial
theorem castProofBoth {G' D':List Fm}(h:G=G')(k:D=D')
    (e:Checked c G D=Checked c G' D')(p:Checked c G D):(cast e p).proof=p.proof:=by subst G';subst D';rfl
end Checked

variable {n r:Nat}{G:List (F n r)}{a b c:F n r}
abbrev FirstTyped (p:Typed G a):Prop:=FirstOnly p.proof

@[simp] theorem firstAssumption (h:a∈G):FirstTyped (assumption h):=Checked.firstSingletonHyp _ _ _
@[simp] theorem firstIntroImp (p:Typed (a::G) b):FirstTyped (introImp p)↔FirstTyped p:=Iff.rfl
@[simp] theorem firstApplyImp (p:Typed G (.imp a b))(q:Typed G a):
 FirstTyped (applyImp p q)↔(a.flat∧b.flat)∧FirstTyped p∧FirstTyped q:=Checked.firstMP p q
@[simp] theorem firstWeaken (p:Typed G b):FirstTyped (weaken (a:=a) p)↔FirstTyped p:=Iff.rfl
@[simp] theorem firstTypedCut (p:Typed G a)(q:Typed (a::G) b):
 FirstTyped (cut p q)↔a.flat∧FirstTyped p∧FirstTyped q:=Checked.firstApplyCut p q
@[simp] theorem firstAndIntro (p:Typed G a)(q:Typed G b):
 FirstTyped (andIntro p q)↔FirstTyped p∧FirstTyped q:=Iff.rfl
@[simp] theorem firstAndLeft (p:Typed G (.and a b)):FirstTyped (andLeft p)↔(a.flat∧b.flat)∧FirstTyped p:=by
 simp [FirstTyped,andLeft,cut,F.flat,F.raw,arith,Bool.and_eq_true,assumption]
@[simp] theorem firstAndRight (p:Typed G (.and a b)):FirstTyped (andRight p)↔(a.flat∧b.flat)∧FirstTyped p:=by
 simp [FirstTyped,andRight,cut,F.flat,F.raw,arith,Bool.and_eq_true,assumption]
@[simp] theorem firstClosedHyp (p:Typed [] a)(H:List (F n r)):FirstTyped (closedHyp p H)↔FirstTyped p:=by
 unfold closedHyp
 exact Checked.firstAppendManyL _ _ _
@[simp] theorem firstAbsurd (p:Typed G a)(q:Typed G (.neg a)):
 FirstOnly (absurd p q).proof↔a.flat∧FirstTyped q∧FirstTyped p:=Checked.firstContradiction p q
@[simp] theorem firstAbsurdBot (p:Typed G F.bot):FirstOnly (absurdBot p).proof↔FirstTyped p:=by
 simp [FirstTyped,absurdBot,arith]
@[simp] theorem firstNegIntro (p:Absurd (a::G)):FirstTyped (negIntro p)↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstContra (p:Absurd (.neg a::G)):FirstTyped (contra p)↔a.flat∧FirstOnly p.proof:=Checked.firstClassical p _
@[simp] theorem firstFalseElim (p:Absurd G)(b:F n r):FirstTyped (falseElim p b)↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstContrad (p:Typed G a)(q:Typed G (.neg a))(b:F n r):
 FirstTyped (contrad p q b)↔a.flat∧FirstTyped q∧FirstTyped p:=by simp [contrad]
@[simp] theorem firstOrIntroL (p:Typed G a)(b:F n r):FirstTyped (orIntroL p b)↔FirstTyped p:=Iff.rfl
@[simp] theorem firstOrIntroR (a:F n r)(p:Typed G b):FirstTyped (orIntroR a p)↔FirstTyped p:=Iff.rfl
@[simp] theorem firstOrElim (p:Typed G (.or a b))(q:Typed (a::G) c)(s:Typed (b::G) c):
 FirstTyped (orElim p q s)↔(a.flat∧b.flat)∧FirstTyped p∧FirstTyped q∧FirstTyped s:=by
 simp [FirstTyped,orElim,F.flat,F.raw,arith,Bool.and_eq_true]
@[simp] theorem firstAllIntroN {a:F (n+1) r}(p:Typed (G.map F.num) a):
    FirstTyped (allIntroN p)↔FirstTyped p:=by
  have hg:(G.map F.num).map F.raw=(G.map F.raw).map (Fm.lift .nat 0):=by simp [List.map_map,Function.comp_def,F.rawNum]
  have e:Checked [n+1,r] ((G.map F.num).map F.raw) [a.raw]=Checked [n+1,r] ((G.map F.raw).map (Fm.lift .nat 0)) [a.raw]:=congrArg (fun l=>Checked [n+1,r] l [a.raw]) hg
  change FirstOnly (Checked.allR (c:=[n,r]) .nat a.raw (by rfl) a.wf (typedWf G []) (cast e p)).proof ↔ FirstOnly p.proof
  rw [Checked.firstAllR,Checked.castProofLeft hg]
@[simp] theorem firstAllElimN {a:F (n+1) r}(p:Typed G (.allN a))(w:N n):
    FirstTyped (allElimN p w)↔a.flat∧FirstTyped p:=by
  let q:=assumption (a:=a.sub w) (G:=a.sub w::G) (.head _)
  have h:=F.rawSub a w
  have hG:(a.sub w).raw::G.map F.raw=a.raw.subst .nat 0 (.num w.raw)::G.map F.raw:=congrArg (fun k=>k::G.map F.raw) h
  have hD:[(a.sub w).raw]=[a.raw.subst .nat 0 (.num w.raw)]:=congrArg (fun k=>[k]) h
  have ec:Checked [n,r] ((a.sub w).raw::G.map F.raw) [(a.sub w).raw] = Checked [n,r] (a.raw.subst .nat 0 (.num w.raw)::G.map F.raw) [a.raw.subst .nat 0 (.num w.raw)] := by rw [hG,hD]
  have er:Checked [n,r] (G.map F.raw) [a.raw.subst .nat 0 (.num w.raw)]=Checked [n,r] (G.map F.raw) [(a.sub w).raw]:=by rw [h]
  change FirstOnly (cast er (Checked.applyCut p (Checked.allL (c:=[n,r]) .nat a.raw (.num w.raw) (by rfl) a.wf (w.has _) (cast ec q)))).proof↔_
  rw [Checked.castProofRight hD.symm,Checked.firstApplyCut,Checked.firstAllL,Checked.castProofBoth hG hD]
  simp [q,F.flat,F.raw,arith]
@[simp] theorem firstExIntroN {a:F (n+1) r}(w:N n)(p:Typed G (a.sub w)):
 FirstTyped (exIntroN w p)↔FirstTyped p:=by
  have h:=F.rawSub a w
  have hD:[(a.sub w).raw]=[a.raw.subst .nat 0 (.num w.raw)]:=congrArg (fun k=>[k]) h
  have e:Checked [n,r] (G.map F.raw) [(a.sub w).raw]=Checked [n,r] (G.map F.raw) [a.raw.subst .nat 0 (.num w.raw)]:=congrArg (fun l=>Checked [n,r] (G.map F.raw) l) hD
  change FirstOnly (Checked.exR (c:=[n,r]) .nat a.raw (.num w.raw) (by rfl) a.wf (w.has _) (cast e p)).proof↔_
  rw [Checked.firstExR,Checked.castProofRight hD]
@[simp] theorem firstExElimN {a:F (n+1) r}(p:Typed G (.exN a))(q:Typed (a::G.map F.num) b.num):
 FirstTyped (exElimN p q)↔a.flat∧FirstTyped p∧FirstTyped q:=by
  have hg:(G.map F.num).map F.raw=(G.map F.raw).map (Fm.lift .nat 0):=by simp [List.map_map,Function.comp_def,F.rawNum]
  have hG:a.raw::(G.map F.num).map F.raw=a.raw::(G.map F.raw).map (Fm.lift .nat 0):=congrArg (fun l=>a.raw::l) hg
  have hD:[b.num.raw]=[b.raw.lift .nat 0]:=congrArg (fun k=>[k]) (F.rawNum b)
  have eL:Checked [n+1,r] (a.raw::(G.map F.num).map F.raw) [b.num.raw]=Checked [n+1,r] (a.raw::(G.map F.raw).map (Fm.lift .nat 0)) [b.num.raw]:=congrArg (fun l=>Checked [n+1,r] l [b.num.raw]) hG
  have eR:Checked [n+1,r] (a.raw::(G.map F.raw).map (Fm.lift .nat 0)) [b.num.raw]=Checked [n+1,r] (a.raw::(G.map F.raw).map (Fm.lift .nat 0)) [b.raw.lift .nat 0]:=congrArg (fun l=>Checked [n+1,r] (a.raw::(G.map F.raw).map (Fm.lift .nat 0)) l) hD
  change FirstOnly (Checked.applyCut p (Checked.exL (c:=[n,r]) .nat a.raw (by rfl) a.wf (typedWf G [b]) (cast eR (cast eL q)))).proof↔_
  rw [Checked.firstApplyCut,Checked.firstExL,Checked.castProofRight hD,Checked.castProofLeft hG]
  rfl

#print axioms firstAllElimN
#print axioms firstExElimN
end ArithmeticCalculusL2
