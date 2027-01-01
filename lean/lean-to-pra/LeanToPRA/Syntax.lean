import PRALogic.ModelArithmetic
import PRALogic.Quantified
import Lean

/-! Named surface forms for the existing literal PRA calculi.
Names are resolved at elaboration time to de Bruijn indices; the result
is an ordinary Object.Tm/Fm or Quantified.Formula, not a second evaluator.
The explicit list is ordered by slot (first name = slot zero). -/
set_option autoImplicit false
namespace Aperture.PRA.Object
open Bridge

def Tm.numeral : Nat → Tm
  | 0 => .zero
  | n+1 => (numeral n).succ

theorem Tm.valNumeral {M : Type} [Ops M] (ν : Nat → M) (n : Nat) :
    (Tm.numeral n).val ν = lit n := by
  induction n with
  | zero => exact Tm.valZero ν
  | succ n ih => rw [Tm.numeral,Tm.valSucc,ih,lit]
end Aperture.PRA.Object

namespace Aperture.PRA.Quantified
def Formula.conj (p q : Formula) := Formula.neg (.imp p q.neg)
def Formula.disj (p q : Formula) := Formula.imp p.neg q

theorem Formula.holdsConj {M : Type} [Ops M] (ν : Nat → M) (p q : Formula) :
    (p.conj q).holds ν ↔ p.holds ν ∧ q.holds ν := by
  classical
  change (¬ (p.holds ν → ¬ q.holds ν)) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction (fun a => h (fun p => False.elim (a p))),
    Classical.byContradiction (fun b => h (fun _ => b))⟩,fun h t=>t h.1 h.2⟩

theorem Formula.holdsDisj {M : Type} [Ops M] (ν : Nat → M) (p q : Formula) :
    (p.disj q).holds ν ↔ p.holds ν ∨ q.holds ν := by
  classical
  change (¬ p.holds ν → q.holds ν) ↔ _
  exact ⟨fun h => (Classical.em (p.holds ν)).imp_right h,
    fun a b => a.elim (fun c => False.elim (b c)) id⟩
end Aperture.PRA.Quantified

namespace LeanToPRA
open Lean
declare_syntax_cat praTerm
syntax ident : praTerm
syntax num : praTerm
syntax "(" praTerm ")" : praTerm
syntax "call[" term "](" sepBy(praTerm, ",") ")" : praTerm
syntax "succ(" praTerm ")" : praTerm
syntax:65 praTerm:65 " + " praTerm:66 : praTerm
syntax:65 praTerm:65 " - " praTerm:66 : praTerm

declare_syntax_cat praForm
syntax praTerm:65 " = " praTerm:65 : praForm
syntax praTerm:65 " != " praTerm:65 : praForm
syntax "false" : praForm
syntax "(" praForm ")" : praForm
syntax:75 "not " praForm:75 : praForm
syntax:60 praForm:61 " and " praForm:60 : praForm
syntax:55 praForm:56 " or " praForm:55 : praForm
syntax:50 praForm:51 " -> " praForm:50 : praForm
syntax:40 "forall " ident ", " praForm:40 : praForm
syntax:40 "exists " ident ", " praForm:40 : praForm

private def slot (x : Name) : List Name → Option Nat
  | [] => none
  | y::ys => if x=y then some 0 else (slot x ys).map Nat.succ

private def vector : List (TSyntax `term) → MacroM (TSyntax `term)
  | [] => `(Fin.elim0)
  | t::ts => do
    let tail ← vector ts
    `(Aperture.PRA.push $t $tail)

private partial def emitTerm (ctx : List Name) (s : TSyntax `praTerm) : MacroM (TSyntax `term) := do
  match s with
  | `(praTerm| $x:ident) =>
    match slot x.getId ctx with
    | none => Macro.throwErrorAt x s!"Undeclared PRA variable '{x.getId}'"
    | some i => `(Aperture.PRA.Object.Tm.var $(quote i))
  | `(praTerm| $n:num) => `(Aperture.PRA.Object.Tm.numeral $n)
  | `(praTerm| ($t:praTerm)) => emitTerm ctx t
  | `(praTerm| succ($t:praTerm)) =>
    let t ← emitTerm ctx t
    `(Aperture.PRA.Object.Tm.succ $t)
  | `(praTerm| $t:praTerm + $u:praTerm) =>
    let t ← emitTerm ctx t; let u ← emitTerm ctx u
    `(Aperture.PRA.Object.Tm.two Aperture.Code.plus $u $t)
  | `(praTerm| $t:praTerm - $u:praTerm) =>
    let t ← emitTerm ctx t; let u ← emitTerm ctx u
    `(Aperture.PRA.Object.Tm.two Aperture.Code.minus $u $t)
  | `(praTerm| call[$f:term]($args:praTerm,*)) =>
    let ts ← args.getElems.toList.mapM (emitTerm ctx)
    match ts with
    | [a] => `(Aperture.PRA.Object.Tm.one $f $a)
    | [a,b] => `(Aperture.PRA.Object.Tm.two $f $a $b)
    | [a,b,c] => `(Aperture.PRA.Object.Tm.three $f $a $b $c)
    | _ =>
      let vs ← vector ts
      `(Aperture.PRA.Object.Tm.op $f $vs)
  | _ => Macro.throwErrorAt s "Invalid PRA term"

private partial def emitMatrix (ctx : List Name) (s : TSyntax `praForm) : MacroM (TSyntax `term) := do
  match s with
  | `(praForm| $t:praTerm = $u:praTerm) =>
    let t ← emitTerm ctx t; let u ← emitTerm ctx u
    `(Aperture.PRA.Object.Fm.eq $t $u)
  | `(praForm| $t:praTerm != $u:praTerm) =>
    let t ← emitTerm ctx t; let u ← emitTerm ctx u
    `(Aperture.PRA.Object.Fm.neg (Aperture.PRA.Object.Fm.eq $t $u))
  | `(praForm| false) => `(Aperture.PRA.Object.Fm.bot)
  | `(praForm| ($p:praForm)) => emitMatrix ctx p
  | `(praForm| not $p:praForm) =>
    let p ← emitMatrix ctx p
    `(Aperture.PRA.Object.Fm.neg $p)
  | `(praForm| $p:praForm and $q:praForm) =>
    let p ← emitMatrix ctx p; let q ← emitMatrix ctx q
    `(Aperture.PRA.Object.Fm.conj $p $q)
  | `(praForm| $p:praForm or $q:praForm) =>
    let p ← emitMatrix ctx p; let q ← emitMatrix ctx q
    `(Aperture.PRA.Object.Fm.disj $p $q)
  | `(praForm| $p:praForm -> $q:praForm) =>
    let p ← emitMatrix ctx p; let q ← emitMatrix ctx q
    `(Aperture.PRA.Object.Fm.imp $p $q)
  | _ => Macro.throwErrorAt s "PRA matrix cannot contain quantifiers"

private partial def emitFormula (ctx : List Name) (s : TSyntax `praForm) : MacroM (TSyntax `term) := do
  match s with
  | `(praForm| forall $x:ident, $p:praForm) =>
    let p ← emitFormula (x.getId::ctx) p
    `(Aperture.PRA.Quantified.Formula.all $p)
  | `(praForm| exists $x:ident, $p:praForm) =>
    let p ← emitFormula (x.getId::ctx) p
    `(Aperture.PRA.Quantified.Formula.ex $p)
  | `(praForm| ($p:praForm)) => emitFormula ctx p
  | `(praForm| false) => `(Aperture.PRA.Quantified.Formula.bot)
  | `(praForm| not $p:praForm) =>
    let p ← emitFormula ctx p
    `(Aperture.PRA.Quantified.Formula.neg $p)
  | `(praForm| $p:praForm and $q:praForm) =>
    let p ← emitFormula ctx p; let q ← emitFormula ctx q
    `(Aperture.PRA.Quantified.Formula.conj $p $q)
  | `(praForm| $p:praForm or $q:praForm) =>
    let p ← emitFormula ctx p; let q ← emitFormula ctx q
    `(Aperture.PRA.Quantified.Formula.disj $p $q)
  | `(praForm| $p:praForm -> $q:praForm) =>
    let p ← emitFormula ctx p; let q ← emitFormula ctx q
    `(Aperture.PRA.Quantified.Formula.imp $p $q)
  | _ =>
    let p ← emitMatrix ctx s
    `(Aperture.PRA.Quantified.Formula.matrix $p)

macro "pra_term[" xs:ident,* "]{" s:praTerm "}" : term =>
  emitTerm (xs.getElems.toList.map (·.getId)) s
macro "pra_matrix[" xs:ident,* "]{" s:praForm "}" : term =>
  emitMatrix (xs.getElems.toList.map (·.getId)) s
macro "pra_formula[" xs:ident,* "]{" s:praForm "}" : term =>
  emitFormula (xs.getElems.toList.map (·.getId)) s

end LeanToPRA
register_simp_attr pra_surface_eval
