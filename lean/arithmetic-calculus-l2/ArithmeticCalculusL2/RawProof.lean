import ArithmeticCalculusL2.Gate
set_option autoImplicit false
set_option warningAsError true
namespace ArithmeticCalculusL2
open Z3Source ArithmeticCalculusL2.Scoped.Aca
noncomputable section
structure Checked (c:Ctx)(G D:List Fm) where
  proof : Pf
  checked : infer c proof=some ⟨G,D⟩
  arithmetic : ACA proof
namespace Checked
variable {c:Ctx}{G D:List Fm}{a b:Fm}
def hyp (c:Ctx)(a:Fm)(h:a.wf c=true):Checked c [a] [a]:=
 ⟨.id a,by simp [infer,h],by trivial⟩
def bot (c:Ctx):Checked c [.bot] []:=⟨.botL,rfl,by trivial⟩
def wkL (a:Fm)(h:a.wf c=true)(p:Checked c G D):Checked c (a::G) D :=
 ⟨.wkL a p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def wkR (a:Fm)(h:a.wf c=true)(p:Checked c G D):Checked c G (a::D):=
 ⟨.wkR a p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def ctrL (p:Checked c (a::a::G) D):Checked c (a::G) D:=
 ⟨.ctrL p.proof,by simp [infer,p.checked],p.arithmetic⟩
def ctrR (p:Checked c G (a::a::D)):Checked c G (a::D):=
 ⟨.ctrR p.proof,by simp [infer,p.checked],p.arithmetic⟩
def moveL {H:List Fm}(k:Nat)(h:insertAt? k a G=some H)(p:Checked c (a::G) D):Checked c H D :=
 ⟨.unfocusL k p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def moveR {H:List Fm}(k:Nat)(h:insertAt? k a D=some H)(p:Checked c G (a::D)):Checked c G H :=
 ⟨.unfocusR k p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def cut (a:Fm)(h:a.wf c=true)(p:Checked c G (a::D))(q:Checked c (a::G) D):Checked c G D :=
 ⟨.cut a p.proof q.proof,by simp [infer,p.checked,q.checked,h],⟨p.arithmetic,q.arithmetic⟩⟩
def negL (p:Checked c G (a::D)):Checked c (.neg a::G) D :=
 ⟨.negL p.proof,by simp [infer,p.checked],p.arithmetic⟩
def negR (p:Checked c (a::G) D):Checked c G (.neg a::D):=
 ⟨.negR p.proof,by simp [infer,p.checked],p.arithmetic⟩
def impL (p:Checked c G (a::D))(q:Checked c (b::G) D):Checked c (.imp a b::G) D :=
 ⟨.impL p.proof q.proof,by simp [infer,p.checked,q.checked],⟨p.arithmetic,q.arithmetic⟩⟩
def impR (p:Checked c (a::G) (b::D)):Checked c G (.imp a b::D):=
 ⟨.impR p.proof,by simp [infer,p.checked],p.arithmetic⟩
def andL1 (b:Fm)(h:b.wf c=true)(p:Checked c (a::G) D):Checked c (.and a b::G) D :=
 ⟨.andL1 b p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def andL2 (a:Fm)(h:a.wf c=true)(p:Checked c (b::G) D):Checked c (.and a b::G) D :=
 ⟨.andL2 a p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def andR (p:Checked c G (a::D))(q:Checked c G (b::D)):Checked c G (.and a b::D):=
 ⟨.andR p.proof q.proof,by simp [infer,p.checked,q.checked],⟨p.arithmetic,q.arithmetic⟩⟩
def orL (p:Checked c (a::G) D)(q:Checked c (b::G) D):Checked c (.or a b::G) D :=
 ⟨.orL p.proof q.proof,by simp [infer,p.checked,q.checked],⟨p.arithmetic,q.arithmetic⟩⟩
def orR1 (b:Fm)(h:b.wf c=true)(p:Checked c G (a::D)):Checked c G (.or a b::D):=
 ⟨.orR1 b p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def orR2 (a:Fm)(h:a.wf c=true)(p:Checked c G (b::D)):Checked c G (.or a b::D):=
 ⟨.orR2 a p.proof,by simp [infer,p.checked,h],p.arithmetic⟩
def allL (s:SortTy)(a:Fm)(w:Tm)(h:c.allows s=true)
 (ha:a.wf (c.push s)=true)(hw:w.has c s=true)
 (p:Checked c (a.subst s 0 w::G) D):Checked c (.all s a::G) D :=
 ⟨.allL s a w p.proof,by simp [infer,p.checked,h,ha,hw],p.arithmetic⟩
def allR (s:SortTy)(a:Fm)(h:c.allows s=true)
 (ha:a.wf (c.push s)=true)(hs:(Z3Source.Seq.mk G D).wf c=true)
 (p:Checked (c.push s) (G.map (Fm.lift s 0)) (a::D.map (Fm.lift s 0))):Checked c G (.all s a::D) :=
 ⟨.allR s a ⟨G,D⟩ p.proof,by simp [infer,p.checked,h,ha,hs,Seq.lift],p.arithmetic⟩
def exR (s:SortTy)(a:Fm)(w:Tm)(h:c.allows s=true)
 (ha:a.wf (c.push s)=true)(hw:w.has c s=true)
 (p:Checked c G (a.subst s 0 w::D)):Checked c G (.ex s a::D) :=
 ⟨.exR s a w p.proof,by simp [infer,p.checked,h,ha,hw],p.arithmetic⟩
def exL (s:SortTy)(a:Fm)(h:c.allows s=true)
 (ha:a.wf (c.push s)=true)(hs:(Z3Source.Seq.mk G D).wf c=true)
 (p:Checked (c.push s) (a::G.map (Fm.lift s 0)) (D.map (Fm.lift s 0))):Checked c (.ex s a::G) D :=
 ⟨.exL s a ⟨G,D⟩ p.proof,by simp [infer,p.checked,h,ha,hs,Seq.lift],p.arithmetic⟩
def induction (c:Ctx)(a:Fm)(h:c.allows .nat=true)
 (ha:a.wf (c.push .nat)=true)(hAr:ArithmeticCalculusL2.arith a=true):Checked c [] [indFormula a]:=
 ⟨.ind a,by simp [infer,h,ha],hAr⟩
def comprehension (c:Ctx)(a:Fm)(h:c.allows .real=true)
 (ha:a.wf (c.push .nat)=true)(hAr:ArithmeticCalculusL2.arith a=true):Checked c [] [compFormula .nat a]:=
 ⟨.comp .nat a,by simp [infer,SortTy.real] at h ⊢;simp_all, hAr⟩
def eqRefl (c:Ctx)(s:SortTy)(t:Tm)(h:c.allows s=true)(ht:t.has c s=true):Checked c [] [.eq s t t]:=
 ⟨.eqRefl s t,by simp [infer,h,ht],by trivial⟩
def eqSubst (c:Ctx)(s:SortTy)(x y:Tm)(a:Fm)(h:c.allows s=true)
 (hx:x.has c s=true)(hy:y.has c s=true)(ha:a.wf (c.push s)=true):
 Checked c [.eq s x y,a.subst s 0 x] [a.subst s 0 y]:=
 ⟨.eqSubst s x y a,by simp [infer,h,hx,hy,ha],by trivial⟩
def pa (c:Ctx)(p:PAAxiom)(h:c.allows .nat=true):Checked c [] [p.formula]:=
 ⟨.pa p,by simp [infer,h],by trivial⟩
#print axioms cut
#print axioms allR
#print axioms comprehension
end Checked
end
end ArithmeticCalculusL2
