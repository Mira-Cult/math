import ArithmeticProofPlans.View

namespace ProofPlans.Tests.AllRules
open Z3Source ProofPlans.Source

/-- Independent literal forward proof fixtures; actual immediate premise terms,
    not supplied goal sequents, drive the inverse packet audit. -/
def children : Pf → List Pf
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p
  | .orR1 _ p | .orR2 _ p | .allL _ _ _ p | .allR _ _ _ p
  | .exR _ _ _ p | .exL _ _ _ p => [p]
  | .cut _ p q | .impL p q | .andR p q | .orL p q => [p,q]
  | _ => []

def replay (ctx : Ctx) (action : Action) (original : Pf) : Bool :=
  match infer ctx original with
  | none => false
  | some conclusion =>
      let g : Goal := ⟨ctx,conclusion⟩
      match rule g action, children original with
      | some (.close p), [] => decide (p.val = original)
      | some (.unary a emit), [p] =>
          if h : infer a.ctx p = some a.seq then decide ((emit ⟨p,h⟩).val = original)
          else false
      | some (.binary a b emit), [p,q] =>
          if hp : infer a.ctx p = some a.seq then
            if hq : infer b.ctx q = some b.seq then decide ((emit ⟨p,hp⟩ ⟨q,hq⟩).val = original)
            else false
          else false
      | _, _ => false

def a : Fm := .bot
def b : Fm := .neg .bot
def p : Pf := .id a
def q : Pf := .id (.eqN .zero .zero)
def body : Fm := .eqN (.var 0) (.var 0)
def w : Tm := .num .zero
def classBody : Fm := .eq .real (.setVar .nat 0) (.setVar .nat 0)
def fixtures : List (Ctx × Action × Pf) := [
  (Ctx.z2,.id,p), (Ctx.z2,.botL,.botL),
  (Ctx.z2,.wkL,.wkL b p), (Ctx.z2,.wkR,.wkR b p),
  (Ctx.z2,.ctrL,.ctrL (.wkL a p)), (Ctx.z2,.ctrR,.ctrR (.wkR a p)),
  (Ctx.z2,.unfocusL 1,.unfocusL 1 (.wkL b p)),
  (Ctx.z2,.unfocusR 1,.unfocusR 1 (.wkR b p)),
  (Ctx.z2,.cut a,.cut a (.wkR a p) (.wkL a p)),
  (Ctx.z2,.negL,.negL p), (Ctx.z2,.negR,.negR p),
  (Ctx.z2,.impL,.impL p (.wkL a .botL)), (Ctx.z2,.impR,.impR p),
  (Ctx.z2,.andL1,.andL1 b p), (Ctx.z2,.andL2,.andL2 b p),
  (Ctx.z2,.andR,.andR p p), (Ctx.z2,.orL,.orL p p),
  (Ctx.z2,.orR1,.orR1 b p), (Ctx.z2,.orR2,.orR2 b p),
  (Ctx.z2,.allL w,.allL .nat body w q),
  (Ctx.z2,.allR,.allR .nat body ⟨[],[]⟩ (.eqRefl .nat (.num (.var 0)))),
  (Ctx.z2,.exR w,.exR .nat body w q),
  (Ctx.z2,.exL,.exL .nat .bot ⟨[],[]⟩ .botL),
  (Ctx.z3,.comp .real classBody,.comp .real classBody),
  (Ctx.z3,.ext .real,.ext .real),
  (Ctx.z2,.ind body,.ind body),
  (Ctx.z2,.eqRefl .nat w,.eqRefl .nat w),
  (Ctx.z2,.eqSubst .nat w w body,.eqSubst .nat w w body),
  (Ctx.z2,.pa .addZero,.pa .addZero)]

theorem allCases : fixtures.length = 29 ∧
    fixtures.all (fun (ctx,t,p) => replay ctx t p) = true := by decide

def inspected (ctx : Ctx) (p : Pf) : Bool :=
  match h : infer ctx p with
  | none => false
  | some q => (inspect (g := ⟨ctx,q⟩) ⟨p,h⟩).isSome

theorem allInspected : fixtures.all (fun (ctx,_,p) => inspected ctx p) = true := by decide
#print axioms allCases
#print axioms allInspected
end ProofPlans.Tests.AllRules
