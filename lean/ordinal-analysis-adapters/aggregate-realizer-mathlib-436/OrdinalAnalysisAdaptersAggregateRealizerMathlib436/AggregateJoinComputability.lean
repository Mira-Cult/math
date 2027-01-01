import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermTransforms
import OrderPotentialTerms

/-! The actual pure higher-type join terms are computed by structural
recursion, preserving binding and the original potential type labels. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderPotential OrderFormation
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def shiftTerm (n : Nat) (t : Term) := t.ren (·+n)
theorem shiftTermComputable : Computable₂ shiftTerm :=
  renPlainComputable (Primrec.nat_add.swap.to_comp)

def joinAllRen (t : Term) := t.ren (fun | 0=>0 | i+1=>i+3)
theorem joinAllRenComputable : Computable joinAllRen := by
  have h : Computable₂ (fun (_ : _root_.Unit) n=>if n=0 then 0 else n+2) :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))).to_comp
  exact ((renPlainComputable h).comp ((Computable.const ()).pair Computable.id)).of_eq fun t=>by
    unfold joinAllRen
    congr
    funext n
    cases n <;> simp

def joinFields (p : _root_.Unit×Ty) (xs : List Term) : Term :=
  let (tag,i,k,a,b):=fields p.2
  let x:=termSlot xs 0
  let y:=termSlot xs 1
  let pt:=potential p.2
  if tag=0 then .var i else
  if tag=1 then .lam pt (.lam pt (.lam (potential a)
    (.app (.app (shiftTerm 3 y) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0))))) else
  if tag=2 then .lam pt (.lam pt (.gen k (.lam (dict k (.var 0))
      (.app (.app (joinAllRen x) (.app (.spec (.var 2) (.var 0)) (.var 0)))
        (.app (.spec (.var 1) (.var 0)) (.var 0)))))) else
  if tag=3 then .gen k (.lam (dict k (.var 0)) x) else
    .app (.spec x (potential b)) y

theorem joinFieldsExact (a : _root_.Unit×Ty) :
    joinTerm a.2=joinFields a ((tyDeps id a).map (fun b=>joinTerm b.2)) := by
  rcases a with ⟨_,t⟩
  cases t <;> rfl

theorem lamC {A : Type} [Primcodable A] {f : A→Ty} {g : A→Term}
    (hf : Computable f) (hg : Computable g) : Computable (fun x=>Term.lam (f x) (g x)) :=
  termLamPR.to_comp.comp hf hg

theorem appC {A : Type} [Primcodable A] {f g : A→Term}
    (hf : Computable f) (hg : Computable g) : Computable (fun x=>Term.app (f x) (g x)) :=
  termAppPR.to_comp.comp hf hg

theorem genC {A : Type} [Primcodable A] {f : A→Kind} {g : A→Term}
    (hf : Computable f) (hg : Computable g) : Computable (fun x=>Term.gen (f x) (g x)) :=
  termGenPR.to_comp.comp hf hg

theorem specC {A : Type} [Primcodable A] {f : A→Term} {g : A→Ty}
    (hf : Computable f) (hg : Computable g) : Computable (fun x=>Term.spec (f x) (g x)) :=
  termSpecPR.to_comp.comp hf hg

attribute [local irreducible] potential dict shiftTerm joinAllRen termSlot fields

theorem joinFieldsComputable : Computable₂ joinFields := by
  let T := (_root_.Unit×Ty)×List Term
  have F := fieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun x:T=>x.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx : Primrec (fun p:T=>termSlot p.2 0) := termSlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p:T=>termSlot p.2 1) := termSlotPrim.comp Primrec.snd (Primrec.const 1)
  have pt : Computable (fun p:T=>potential p.1.2) := potentialComputable.comp (Computable.snd.comp Computable.fst)
  have pa := potentialComputable.comp ha.to_comp
  have pb := potentialComputable.comp hb.to_comp
  have dk := dictComputable.comp hk.to_comp (Computable.const (Ty.var 0))
  have arr := lamC pt (lamC pt (lamC pa (appC (appC
    (shiftTermComputable.comp (Computable.const 3) hy.to_comp) (Computable.const (Term.app (.var 2) (.var 0))))
    (Computable.const (Term.app (.var 1) (.var 0))))))
  have all := lamC pt (lamC pt (genC hk.to_comp (lamC dk (appC (appC
    (joinAllRenComputable.comp hx.to_comp) (Computable.const (Term.app (.spec (.var 2) (.var 0)) (.var 0))))
    (Computable.const (Term.app (.spec (.var 1) (.var 0)) (.var 0)))))))
  have lam := genC hk.to_comp (lamC dk hx.to_comp)
  have app := appC (specC hx.to_comp pb) hy.to_comp
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (termVarPR.to_comp.comp hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp arr
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp all
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp lam app)))

theorem joinTermComputable : Computable joinTerm :=
  (typeStructuralComputable (binder:=id) Computable.id (.var 0) joinFields joinFieldsComputable _
    joinFieldsExact).comp ((Computable.const ()).pair Computable.id)

theorem inContextComputable : Computable₂ inContext :=
  (shiftTermComputable.comp (Primrec.list_length.comp (signatureContextPrim.comp Primrec.fst)).to_comp
    Computable.snd).of_eq fun p=>by
      unfold shiftTerm inContext
      congr
      funext i
      omega

theorem joinAtComputable : Computable (fun p : Signature×Term×Term=>joinAt p.1 p.2.1 p.2.2) :=
  appC (appC (inContextComputable.comp Computable.fst
    (joinTermComputable.comp (signatureResultPrim.to_comp.comp Computable.fst)))
    (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd)

#print axioms joinTermComputable
#print axioms joinAtComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
