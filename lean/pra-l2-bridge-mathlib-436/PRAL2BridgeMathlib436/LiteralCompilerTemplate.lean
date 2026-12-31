import PRAL2BridgeMathlib436.LiteralFormulaTemplates

/-! The actual printer for a totality certificate is precisely raw
substitution of the dynamic numeral in one fixed compiler-generated
template. No correctness claim is inferred merely from standard inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.CodedOmega.Literal
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge Aperture.Code Aperture.PRA
open ModelArithmetic

theorem compileTemplateRead {m : Nat} (r : PR m) (ts : Fin m→TermTemplate) (out : TermTemplate) :
    FormulaTemplate (compileFamily r (fun i=>(ts i).family) out.family)
      (compile r (fun i=>(ts i).template) out.template) := by
  induction r generalizing out with
  | zero=>exact templateEq (.const .zero (by decide)) out
  | succ=>exact templateEq (ts 0).succ out
  | proj i=>exact templateEq (ts i) out
  | @comp n m r rs ih jh=>
    let lo:=bound (fun i=>(ts i).family.term 0) (out.family.term 0)
    have hLo:11<lo:=boundEleven _ _
    let zs : Fin m→TermTemplate:=fun i=>.const (.var (lo+i.val)) (by simp [PALogic.Spec.PA.Term.vars]; omega)
    have hp := templateConjList
      (fun i e=>compile (rs i) (fun j=>(ts j).family.term e) ((zs i).family.term e))
      (fun i=>compile (rs i) (fun j=>(ts j).template) (zs i).template)
      (fun i=>compileFamily (rs i) (fun j=>(ts j).family) (zs i).family)
      (fun i=>jh i ts (zs i))
    have hh:=templateQuantify lo m (by omega) (templateAnd hp (ih zs out))
    have eq:compile (.comp r rs) (fun i=>(ts i).template) out.template=
      quantify lo m (Form.and
        (conjList (List.ofFn (fun i=>compile (rs i) (fun j=>(ts j).template) (zs i).template)))
        (compile r (fun i=>(zs i).template) out.template)) := by
      simp only [compile,compSyntax,templateBound ts out,zs,TermTemplate.const,lo]
    intro M _ _ z
    have hv:=hh M z
    exact hv.trans (congrArg (fun p=>subFormM true (lit 2) (numeralM z) (lit (formCode (L2Logic.L2.ofPA p)))) eq).symm
  | @recN n base step ib is=>
    let lo:=bound (fun i=>(ts i).family.term 0) (out.family.term 0)
    have hLo:11<lo:=boundEleven _ _
    let B:=lo+0
    let C:=lo+1
    let I:=lo+2
    let U:=lo+3
    let V:=lo+4
    let vb:=TermTemplate.const (.var B) (by simp [PALogic.Spec.PA.Term.vars,B]; omega)
    let vc:=TermTemplate.const (.var C) (by simp [PALogic.Spec.PA.Term.vars,C]; omega)
    let vi:=TermTemplate.const (.var I) (by simp [PALogic.Spec.PA.Term.vars,I]; omega)
    let vu:=TermTemplate.const (.var U) (by simp [PALogic.Spec.PA.Term.vars,U])
    let vv:=TermTemplate.const (.var V) (by simp [PALogic.Spec.PA.Term.vars,V])
    let rest:Fin n→TermTemplate:=fun i=>ts i.succ
    let args:Fin (n+2)→TermTemplate:=Fin.cases vu (Fin.cases vi rest)
    have pb:=ib rest vu
    have ps:=is args vv
    have b0:=templateBeta vb vc (.const .zero (by decide)) vu
    have bi:=templateBeta vb vc vi vu
    have bn:=templateBeta vb vc vi.succ vv
    have ini:=templateEx U (by dsimp [U]; omega) (templateAnd b0 pb)
    have mov:=templateBAll I (by dsimp [I]; omega) (ts 0)
      (templateEx U (by dsimp [U]; omega) (templateEx V (by dsimp [V]; omega) (templateAnd bi (templateAnd bn ps))))
    have las:=templateEx I (by dsimp [I]; omega) (templateEx U (by dsimp [U]; omega)
      (templateAnd (templateEq vi (ts 0)) (templateAnd bi (templateEq vu out))))
    have hh:=templateEx B (by dsimp [B]; omega) (templateEx C (by dsimp [C]; omega) (templateAnd ini (templateAnd mov las)))
    have eargs:(fun i=>(args i).family)=Fin.cases vu.family (Fin.cases vi.family (fun i=>(ts i.succ).family)):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    have ea:(fun i=>(args i).template)=Fin.cases (.var U) (Fin.cases (.var I) (fun i=>(ts i.succ).template)):=by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    have eq : compile (.recN base step) (fun i=>(ts i).template) out.template=
      Form.ex B (Form.ex C (Form.and
        (Form.ex U (Form.and (betaForm vb.template vc.template .zero vu.template)
          (compile base (fun i=>(rest i).template) vu.template)))
        (Form.and
          (Form.bAll I (ts 0).template (Form.ex U (Form.ex V
            (Form.and (betaForm vb.template vc.template vi.template vu.template)
              (Form.and (betaForm vb.template vc.template vi.succ.template vv.template)
                (compile step (fun i=>(args i).template) vv.template))))))
          (Form.ex I (Form.ex U (Form.and (.eq vi.template (ts 0).template)
            (Form.and (betaForm vb.template vc.template vi.template vu.template) (.eq vu.template out.template)))))))) := by
      simp only [compile,recSyntax,templateBound ts out,ea];rfl
    intro M _ _ z
    have hv:=hh M z
    have pg:=congrArg (fun av : Fin (n+2)→TermCodeFamily =>
      let bcode:=compileFamily base (fun i=>(rest i).family) vu.family
      let scode:=compileFamily step av vv.family
      let b0code:=fBeta vb.family vc.family (.const .zero) vu.family
      let bicode:=fBeta vb.family vc.family vi.family vu.family
      let bncode:=fBeta vb.family vc.family vi.succ.family vv.family
      let icode:=fEx U (fAnd b0code bcode)
      let mcode:=fBAll I (ts 0).family (fEx U (fEx V (fAnd bicode (fAnd bncode scode))))
      let lcode:=fEx I (fEx U (fAnd (fEq vi.family (ts 0).family) (fAnd bicode (fEq vu.family out.family))))
      (fEx B (fEx C (fAnd icode (fAnd mcode lcode)))).program) eargs
    have hp := congrArg (fun p=>at1 p z) pg
    exact hp.symm.trans (hv.trans (congrArg (fun p=>subFormM true (lit 2) (numeralM z) (lit (formCode (L2Logic.L2.ofPA p)))) eq).symm)

end L2Logic.CodedOmega.Literal

