import OriginalSeedRecoder.Transport.OmegaHeight
import Lean

/-! Generate the typed evaluation-natural transformation equation for an
arbitrary-model term constructor. Only the explicitly selected simplifier
equations are used. No proof, symbol interpretation, or evaluation is assumed.

The caller gives the real constructor, its static natural parameters (if
any), its unary PR arguments and the definitional equations. The binder
and both sides of the evaluation equality are constructed automatically
and the original omega_quote simp extension receives the checked theorem.
-/
open Lean in
set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident
    " static " "[" ns:ident,* "]" " mq_args " "[" ps:ident,* "]" " at " point:ident " using " "[" hs:term,* "]" : command => do
  let staticIds := ns.getElems
  let dynamicIds := ps.getElems
  let staticTerms ← staticIds.mapM fun x => `(term| $x:ident)
  let dynamicTerms ← dynamicIds.mapM fun x => `(term| $x:ident)
  let evaluatedTerms ← dynamicIds.mapM fun x => `(term| at1 $x:ident $point:ident)
  let lhsArgs := staticTerms ++ dynamicTerms
  let rhsArgs := staticTerms ++ evaluatedTerms
  let lhs ← if lhsArgs.isEmpty then `(term| at1 ($op:ident) $point:ident)
    else `(term| at1 ($op:ident $lhsArgs*) $point:ident)
  let rhs ← if rhsArgs.isEmpty then `(term| $op:ident)
    else `(term| $op:ident $rhsArgs*)
  let mut rules : TSyntaxArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] := #[]
  for h in hs.getElems do
    let rule ← `(Parser.Tactic.simpLemma| $h:term)
    rules := rules.push rule
  if staticIds.isEmpty then
    if dynamicIds.isEmpty then
      `(@[omega_quote] theorem $n ($point:ident : M) : $lhs = $rhs := by simp only [$rules,*])
    else
      `(@[omega_quote] theorem $n ($dynamicIds* : PR 1) ($point:ident : M) : $lhs = $rhs := by simp only [$rules,*])
  else
    if dynamicIds.isEmpty then
      `(@[omega_quote] theorem $n ($staticIds* : Nat) ($point:ident : M) : $lhs = $rhs := by simp only [$rules,*])
    else
      `(@[omega_quote] theorem $n ($staticIds* : Nat) ($dynamicIds* : PR 1) ($point:ident : M) :
        $lhs = $rhs := by simp only [$rules,*])

/- The common recipe unfolds just the constructor and uses established
   quotation equations. Extra definitions are explicit at the call site. -/
set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " [" ps:ident,* "]" : command =>
  `(declare_model_quote $n for $op static [] mq_args [$ps,*] at u using [$op:ident, omega_quote])

set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " [" ps:ident,* "]" " unfolding " "[" hs:term,* "]" : command =>
  `(declare_model_quote $n for $op static [] mq_args [$ps,*] at u using [$hs,*, omega_quote])

set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " static " "[" ns:ident,* "]" " [" ps:ident,* "]" " unfolding " "[" hs:term,* "]" : command =>
  `(declare_model_quote $n for $op static [$ns,*] mq_args [$ps,*] at u using [$hs,*, omega_quote])


set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " [" ps:ident,* "]" " at " point:ident : command =>
  `(declare_model_quote $n for $op static [] mq_args [$ps,*] at $point using [$op:ident, omega_quote])

set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " [" ps:ident,* "]" " at " point:ident " unfolding " "[" hs:term,* "]" : command =>
  `(declare_model_quote $n for $op static [] mq_args [$ps,*] at $point using [$hs,*, omega_quote])

set_option hygiene false in
macro "declare_model_quote " n:ident " for " op:ident " static " "[" ns:ident,* "]" " [" ps:ident,* "]" " at " point:ident " unfolding " "[" hs:term,* "]" : command =>
  `(declare_model_quote $n for $op static [$ns,*] mq_args [$ps,*] at $point using [$hs,*, omega_quote])
