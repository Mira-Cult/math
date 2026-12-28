import ProofPlans.Core
import ArithmeticCalculus.Derivation

/-! Backward plans for the actual Stock source calculus. An action carries only
    data not determined by its goal (e.g. a cut formula or existential witness).
    Each emitted node is certified against the existing recursive checker. -/
namespace ProofPlans.Source
open Z3Source

structure Goal where
  ctx : Ctx
  seq : Seq
  deriving DecidableEq, Repr

def Checked (g : Goal) := { p : Pf // infer g.ctx p = some g.seq }

private def closed (g : Goal) (p : Pf) : Option (Ticket Checked g) :=
  if h : infer g.ctx p = some g.seq then some (.close ⟨p,h⟩) else none

inductive Action where
  | id
  | botL
  | wkL | wkR | ctrL | ctrR
  | unfocusL (k : Nat) | unfocusR (k : Nat)
  | cut (a : Fm)
  | negL | negR | impL | impR
  | andL1 | andL2 | andR
  | orL | orR1 | orR2
  | allL (w : Tm) | allR
  | exR (w : Tm) | exL
  | comp (elem : SortTy) (phi : Fm)
  | ext (elem : SortTy)
  | ind (phi : Fm)
  | eqRefl (s : SortTy) (t : Tm)
  | eqSubst (s : SortTy) (t1 t2 : Tm) (phi : Fm)
  | pa (ax : PAAxiom)
  | exact (p : Pf)
  deriving Repr

def rule : (g : Goal) → Action → Option (Ticket Checked g)
  | ⟨ctx,⟨a :: ant, suc⟩⟩, .id => closed ⟨ctx,⟨a :: ant, suc⟩⟩ (.id a)
  | g, .botL => closed g .botL
  | ⟨ctx,⟨a::ant,suc⟩⟩, .wkL =>
      if h : a.wf ctx = true then
        some (.unary ⟨ctx,⟨ant,suc⟩⟩ fun p =>
          ⟨.wkL a p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨ant,a::suc⟩⟩, .wkR =>
      if h : a.wf ctx = true then
        some (.unary ⟨ctx,⟨ant,suc⟩⟩ fun p =>
          ⟨.wkR a p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨a::ant,suc⟩⟩, .ctrL =>
      some (.unary ⟨ctx,⟨a::a::ant,suc⟩⟩ fun p =>
        ⟨.ctrL p.val, by simp [infer,p.property]⟩)
  | ⟨ctx,⟨ant,a::suc⟩⟩, .ctrR =>
      some (.unary ⟨ctx,⟨ant,a::a::suc⟩⟩ fun p =>
        ⟨.ctrR p.val, by simp [infer,p.property]⟩)
  | ⟨ctx,⟨ant,suc⟩⟩, .unfocusL k =>
      match ant[k]? with
      | some a =>
          let rest := ant.eraseIdx k
          if h : insertAt? k a rest = some ant then
            some (.unary ⟨ctx,⟨a::rest,suc⟩⟩ fun p =>
              ⟨.unfocusL k p.val, by simp [infer,p.property,h]⟩)
          else none
      | none => none
  | ⟨ctx,⟨ant,suc⟩⟩, .unfocusR k =>
      match suc[k]? with
      | some a =>
          let rest := suc.eraseIdx k
          if h : insertAt? k a rest = some suc then
            some (.unary ⟨ctx,⟨ant,a::rest⟩⟩ fun p =>
              ⟨.unfocusR k p.val, by simp [infer,p.property,h]⟩)
          else none
      | none => none
  | ⟨ctx,⟨ant,suc⟩⟩, .cut a =>
      if h : a.wf ctx = true then
        some (.binary ⟨ctx,⟨ant,a::suc⟩⟩ ⟨ctx,⟨a::ant,suc⟩⟩ fun p q =>
          ⟨.cut a p.val q.val, by simp [infer,h,p.property,q.property]⟩)
      else none
  | ⟨ctx,⟨.neg a::ant,suc⟩⟩, .negL =>
      some (.unary ⟨ctx,⟨ant,a::suc⟩⟩ fun p =>
        ⟨.negL p.val, by simp [infer,p.property]⟩)
  | ⟨ctx,⟨ant,.neg a::suc⟩⟩, .negR =>
      some (.unary ⟨ctx,⟨a::ant,suc⟩⟩ fun p =>
        ⟨.negR p.val, by simp [infer,p.property]⟩)
  | ⟨ctx,⟨.imp a b::ant,suc⟩⟩, .impL =>
      some (.binary ⟨ctx,⟨ant,a::suc⟩⟩ ⟨ctx,⟨b::ant,suc⟩⟩ fun p q =>
        ⟨.impL p.val q.val, by simp [infer,p.property,q.property]⟩)
  | ⟨ctx,⟨ant,.imp a b::suc⟩⟩, .impR =>
      some (.unary ⟨ctx,⟨a::ant,b::suc⟩⟩ fun p =>
        ⟨.impR p.val, by simp [infer,p.property]⟩)
  | ⟨ctx,⟨.and a b::ant,suc⟩⟩, .andL1 =>
      if h : b.wf ctx = true then
        some (.unary ⟨ctx,⟨a::ant,suc⟩⟩ fun p =>
          ⟨.andL1 b p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨.and a b::ant,suc⟩⟩, .andL2 =>
      if h : a.wf ctx = true then
        some (.unary ⟨ctx,⟨b::ant,suc⟩⟩ fun p =>
          ⟨.andL2 a p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨ant,.and a b::suc⟩⟩, .andR =>
      some (.binary ⟨ctx,⟨ant,a::suc⟩⟩ ⟨ctx,⟨ant,b::suc⟩⟩ fun p q =>
        ⟨.andR p.val q.val, by simp [infer,p.property,q.property]⟩)
  | ⟨ctx,⟨.or a b::ant,suc⟩⟩, .orL =>
      some (.binary ⟨ctx,⟨a::ant,suc⟩⟩ ⟨ctx,⟨b::ant,suc⟩⟩ fun p q =>
        ⟨.orL p.val q.val, by simp [infer,p.property,q.property]⟩)
  | ⟨ctx,⟨ant,.or a b::suc⟩⟩, .orR1 =>
      if h : b.wf ctx = true then
        some (.unary ⟨ctx,⟨ant,a::suc⟩⟩ fun p =>
          ⟨.orR1 b p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨ant,.or a b::suc⟩⟩, .orR2 =>
      if h : a.wf ctx = true then
        some (.unary ⟨ctx,⟨ant,b::suc⟩⟩ fun p =>
          ⟨.orR2 a p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨.all s a::ant,suc⟩⟩, .allL w =>
      if h : (ctx.allows s && a.wf (ctx.push s) && w.has ctx s) = true then
        some (.unary ⟨ctx,⟨a.subst s 0 w::ant,suc⟩⟩ fun p =>
          ⟨.allL s a w p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨ant,.all s a::suc⟩⟩, .allR =>
      let side : Seq := ⟨ant,suc⟩
      if h : (ctx.allows s && a.wf (ctx.push s) && side.wf ctx) = true then
        let lifted := side.lift s 0
        some (.unary ⟨ctx.push s,⟨lifted.ant,a::lifted.suc⟩⟩ fun p =>
          ⟨.allR s a side p.val, by simp [infer,h,p.property,lifted,side]⟩)
      else none
  | ⟨ctx,⟨ant,.ex s a::suc⟩⟩, .exR w =>
      if h : (ctx.allows s && a.wf (ctx.push s) && w.has ctx s) = true then
        some (.unary ⟨ctx,⟨ant,a.subst s 0 w::suc⟩⟩ fun p =>
          ⟨.exR s a w p.val, by simp [infer,h,p.property]⟩)
      else none
  | ⟨ctx,⟨.ex s a::ant,suc⟩⟩, .exL =>
      let side : Seq := ⟨ant,suc⟩
      if h : (ctx.allows s && a.wf (ctx.push s) && side.wf ctx) = true then
        let lifted := side.lift s 0
        some (.unary ⟨ctx.push s,⟨a::lifted.ant,lifted.suc⟩⟩ fun p =>
          ⟨.exL s a side p.val, by simp [infer,h,p.property,lifted,side]⟩)
      else none
  | g, .comp s a => closed g (.comp s a)
  | g, .ext s => closed g (.ext s)
  | g, .ind a => closed g (.ind a)
  | g, .eqRefl s t => closed g (.eqRefl s t)
  | g, .eqSubst s t u a => closed g (.eqSubst s t u a)
  | g, .pa ax => closed g (.pa ax)
  | g, .exact p => closed g p
  | _, _ => none

abbrev Script := Recipe Action
def elaborate (g : Goal) (s : Script) : Option (Plan Checked g) :=
  compile Checked rule g s

/-- The emitted literal source proof has exactly the requested checked sequent. -/
theorem assembled {g : Goal} (p : Plan Checked g) (e : Evidence Checked p.obligations) :
    infer g.ctx (Plan.assemble Checked p e).val = some g.seq := (Plan.assemble Checked p e).property

#print axioms assembled
end ProofPlans.Source
