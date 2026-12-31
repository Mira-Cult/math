import OrdinalAnalysisAdaptersOrbitPositions436.UniformDomain
import Mathlib.Computability.PartrecCode
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

/-- Lazy branching for two partial-recursive functions; the unselected
branch is never run. -/
theorem partialIf {X Y:Type}[Primcodable X][Primcodable Y]
    {c:X→Bool}{f g:X→.Y}(hc:Computable c)(hf:Partrec f)(hg:Partrec g):
    Partrec (fun x=>if c x then f x else g x):=by
  let tag:X→_root_.Unit⊕_root_.Unit:=fun x=>if c x then .inl () else .inr ()
  have ht:Computable tag:=ifComp hc (Computable.const (Sum.inl () : _root_.Unit⊕_root_.Unit)) (Computable.const (Sum.inr () : _root_.Unit⊕_root_.Unit))
  have hl:Partrec₂ (fun x (_:_root_.Unit)=>(f x).map (Sum.inl (β:=_root_.Unit))):=
    ((hf.comp Computable.fst).map (Computable.sumInl.comp Computable.snd).to₂).to₂
  have hr:Computable₂ (fun (_:X) (_:_root_.Unit)=>(Sum.inr () : Y⊕_root_.Unit)):= (Computable.const _).to₂
  have hfirst:Partrec (fun x=>Sum.casesOn (tag x) (fun _=>(f x).map (Sum.inl (β:=_root_.Unit))) (fun _=>Part.some (.inr ()))):=
    Partrec.sumCasesOn_left ht hl hr
  have hleft:Computable₂ (fun (_:X×(Y⊕_root_.Unit)) (y:Y)=>y):=(Computable.snd).to₂
  have hright:Partrec₂ (fun (p:X×(Y⊕_root_.Unit)) (_:_root_.Unit)=>g p.1):=
    (hg.comp (Computable.fst.comp Computable.fst)).to₂
  have hsecond:Partrec₂ (fun (x:X) (s:Y⊕_root_.Unit)=>Sum.casesOn s Part.some (fun _=>g x)):=
    (Partrec.sumCasesOn_right Computable.snd hleft hright).to₂
  exact (hfirst.bind hsecond).of_eq (fun x=>by cases h:c x <;>simp [tag,h])

open Nat.Partrec.Code ParameterFreeReaders.Buchholz

abbrev MachineCode := Nat.Partrec.Code
def branchCall (c:MachineCode)(t:Nat)(p:Nat×Nat):Part Nat:=
  eval c (Nat.pair t (Nat.pair p.1 p.2))
theorem branchCallPart {X:Type}[Primcodable X]{c:X→MachineCode}{t:X→Nat}{p:X→Nat×Nat}
    (hc:Computable c)(ht:Computable t)(hp:Computable p):Partrec (fun x=>branchCall (c x) (t x) (p x)):=
  eval_part.comp hc (Primrec₂.pair.to_comp.comp ht
    (Primrec₂.pair.to_comp.comp (Computable.fst.comp hp) (Computable.snd.comp hp)))

theorem repeatCodeJoint:Computable (fun p:Nat×Nat×Nat=>repeatCode p.1 p.2.1 p.2.2):=
  Computable.nat_rec (Computable.snd.comp Computable.snd) (Computable.const 0)
    ((rawConsCodeComp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp Computable.snd)).to₂)

def loopPartial (I:Index)(c:MachineCode)(t μ n:Nat):Part Nat:=
  Nat.rec (Part.some (code (unit I))) (fun _ ih=>ih.bind (fun x=>
    (branchCall c t (1,x)).map (fun y=>rawConsCode μ y 0))) n

theorem loopPartialPart {X:Type}[Primcodable X](I:Index){c:X→MachineCode}{t μ n:X→Nat}
    (hc:Computable c)(ht:Computable t)(hm:Computable μ)(hn:Computable n):
    Partrec (fun x=>loopPartial I (c x) (t x) (μ x) (n x)):=by
  let Y:=X×Nat×Nat
  have pX:Computable (fun p:Y=>p.1):=Computable.fst
  have px:Computable (fun p:Y=>p.2.2):=Computable.snd.comp Computable.snd
  have hcall:Partrec (fun p:Y=>branchCall (c p.1) (t p.1) (1,p.2.2)):=
    branchCallPart (hc.comp pX) (ht.comp pX) ((Computable.const 1).pair px)
  have hmap:Computable₂ (fun (p:Y) y=>rawConsCode (μ p.1) y 0):=
    (rawConsCodeComp (hm.comp (Computable.fst.comp Computable.fst)) Computable.snd (Computable.const 0)).to₂
  exact Partrec.nat_rec hn (Computable.const (code (unit I))).partrec (hcall.map hmap).to₂

#print axioms partialIf
#print axioms loopPartialPart
end NativeLongAsk.OrderSemantic.OrbitPosition
