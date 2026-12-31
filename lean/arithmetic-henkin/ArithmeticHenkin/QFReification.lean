import PRALogic.Syntax
import PRALogic.Completeness

/-! Reification of the original semantic PRA term/formula predicates
using a surjective numerical assignment of term names. This uses
Ops only: induction of the canonical model is not assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Object
open Aperture.PRA Aperture.Bridge
variable {M:Type} [Aperture.PRA.Ops M]

theorem reifyTerm (ν:Nat→M)(surj:∀ x,∃ i,ν i=x){f:M→M}(h:Aperture.PRA.Term f):
    ∃ t:Tm,∀ x,t.val (extend x ν)=f x:=by
  induction h with
  | arg=>exact ⟨.var 0,fun _=>rfl⟩
  | par a=>obtain ⟨i,e⟩:=surj a;exact ⟨.var (i+1),fun _=>e⟩
  | call g _ ih=>
    refine ⟨.op g (fun i=>Classical.choose (ih i)),?_⟩
    intro x
    rw [Tm.val]
    exact congrArg (eval g) (funext fun i=>Classical.choose_spec (ih i) x)

theorem reifyQF (ν:Nat→M)(surj:∀ x,∃ i,ν i=x){p:M→Prop}(h:QF p):
    ∃ f:Fm,∀ x,f.holds (extend x ν)↔p x:=by
  induction h with
  | eq ht hu=>
    obtain ⟨t,e⟩:=reifyTerm ν surj ht
    obtain ⟨u,f⟩:=reifyTerm ν surj hu
    exact ⟨.eq t u,fun x=>by rw [Fm.holds,e,f]⟩
  | bot=>exact ⟨.bot,fun _=>Iff.rfl⟩
  | imp _ _ ih jh=>
    obtain ⟨p,e⟩:=ih;obtain ⟨q,f⟩:=jh
    exact ⟨.imp p q,fun x=>by rw [Fm.holds,e,f]⟩
  | conj _ _ ih jh=>
    obtain ⟨p,e⟩:=ih;obtain ⟨q,f⟩:=jh
    exact ⟨.conj p q,fun x=>by rw [Fm.holdsConj,e,f]⟩
  | disj _ _ ih jh=>
    obtain ⟨p,e⟩:=ih;obtain ⟨q,f⟩:=jh
    exact ⟨.disj p q,fun x=>by rw [Fm.holdsDisj,e,f]⟩

#print axioms reifyTerm
#print axioms reifyQF
end Aperture.PRA.Object
