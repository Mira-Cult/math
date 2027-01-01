import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetPR
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv

/-! Reverse reading of the actual finite-row source language into the
arithmetic definable-set universe with threshold P and bundled rows Q.
The arithmetic atom dictionary is explicit, and the bounded row
condition excludes unbound row constants. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace L2Logic.ACA0.DefinableSets
variable {M : Type} {A : Arithmetic M} {P Q : M→Prop} {k : Nat}
namespace Def
theorem congr {p q : (Fin k→M)→Prop} (d : Def A P Q k p)
    (h : ∀ xs,p xs↔q xs) : Def A P Q k q := (funext (fun xs=>propext (h xs))) ▸ d

theorem conj {p q : (Fin k→M)→Prop} (d : Def A P Q k p) (e : Def A P Q k q) :
    Def A P Q k (fun xs=>p xs∧q xs) :=
  (Def.neg (Def.imp d (Def.neg e))).congr (fun xs=>by
    constructor
    · intro h
      exact ⟨Classical.byContradiction (fun hp=>h (fun h'=>False.elim (hp h'))),Classical.byContradiction (fun hq=>h (fun _=>hq))⟩
    · rintro ⟨hp,hq⟩ h
      exact h hp hq)

theorem disj {p q : (Fin k→M)→Prop} (d : Def A P Q k p) (e : Def A P Q k q) :
    Def A P Q k (fun xs=>p xs∨q xs) :=
  (Def.imp (Def.neg d) e).congr (fun xs=>by
    constructor
    · intro h
      by_cases hp : p xs
      · exact Or.inl hp
      · exact Or.inr (h hp)
    · intro h hp
      exact h.resolve_left hp)

theorem ex {p : (Fin (k+1)→M)→Prop} (d : Def A P Q (k+1) p) :
    Def A P Q k (fun xs=>∃ a,p (Fin.cases a xs)) :=
  (Def.neg (Def.all (Def.neg d))).congr (fun _=>Classical.not_forall_not)
end Def
end L2Logic.ACA0.DefinableSets

namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDSetReverse : Ops M := modelOps parity s
local instance instModelOpenProgressDSetReverse : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s

theorem rowDSetDef (i : Nat) (hi : i<B.operators.length) :
    Def A P Q 1 (fun xs=>s.rowRel ES HE i (xs 0)) := by
  let pairP : PR 2 := Aperture.Code.pair (.proj 0) (.proj 1)
  let es : Fin 3→Expr M 2 := Fin.cases (.at 0) (fun j=>Fin.cases (.constant (lit i)) (fun _=>.at 1) j)
  have hd := Def.subst es (actualPRDef parity s pairP)
  have hq : Def A P Q 2 (fun xs=>bundledRows parity s (xs 0)) := Def.right (.at 0)
  apply (Def.ex (Def.conj hd hq)).congr
  intro xs
  have he (y : M) :
      eval pairP (fun j=>(es j.succ).eval A (Fin.cases y xs))=pairN (lit i) (xs 0 : M) := by
    unfold pairP
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  change (∃ y,y=eval pairP (fun j=>(es j.succ).eval A (Fin.cases y xs)) ∧ bundledRows parity s y) ↔ _
  constructor
  · rintro ⟨y,hy,hQ⟩
    rw [he] at hy
    rw [hy] at hQ
    exact (bundledRowAt parity s ⟨i,hi⟩ (xs 0)).mp hQ
  · intro h
    exact ⟨_,(he _).symm,(bundledRowAt parity s ⟨i,hi⟩ (xs 0)).mpr h⟩

def exprBump {k : Nat} (a : Expr M k) : Nat→Expr M k
  | 0=>a
  | j+1=>.succ (exprBump a j)

theorem exprBumpRead {k : Nat} (a : Expr M k) (j : Nat) (xs : Fin k→M) :
    (exprBump parity s a j).eval A xs=bumpValue parity s (a.eval A xs) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>change S ((exprBump parity s a j).eval A xs)=S (bumpValue parity s (a.eval A xs) j);rw [ih]

def sourceTermExpr {k : Nat} (ρ : Nat→Expr M k) : NTerm→Expr M k
  | .var i=>ρ i
  | .num i=>.constant (lit i)
  | .shifted i j=>exprBump parity s (ρ i) (j+1)

theorem sourceTermExprRead {k : Nat} (ρ : Nat→Expr M k) (t : NTerm) (xs : Fin k→M) :
    (sourceTermExpr parity s ρ t).eval A xs=s.termValue ES HE t (fun i=>(ρ i).eval A xs) := by
  cases t with
  | var i=>
    change (ρ i).eval A xs=s.termValue ES HE (.var i) (fun j=>(ρ j).eval A xs)
    exact (s.termValueVar ES HE (fun j=>(ρ j).eval A xs) i).symm
  | num n=>exact numeralTermAny parity s n _
  | shifted i j=>
    change (exprBump parity s (ρ i) (j+1)).eval A xs=
      s.termValue ES HE ((NTerm.var i).add (j+1)) (fun i=>(ρ i).eval A xs)
    rw [exprBumpRead parity s,termValueAdd parity s,s.termValueVar]

def sourceExprLift {k : Nat} (ρ : Nat→Expr M k) : Nat→Expr M (k+1)
  | 0=>.at 0
  | j+1=>(ρ j).rename Fin.succ

theorem sourceExprLiftRead {k : Nat} (ρ : Nat→Expr M k) (xs : Fin k→M) (v : M) :
    (fun j=>(sourceExprLift parity s ρ j).eval A (Fin.cases v xs))=
      Seed.bindEnv v (fun j=>(ρ j).eval A xs) := by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>
    change ((ρ j).rename Fin.succ).eval A (Fin.cases v xs)=(ρ j).eval A xs
    rw [Expr.renameEval]
    rfl

/-- The exact source arithmetical alphabet which the native DSet
domain is required to interpret. This dictionary is supplied for
the concrete sharp comparison, not for arbitrary extra predicates. -/
def AtomDictionary : Prop :=
  ∀ sym k, Def A P Q k (fun xs=>s.arithRel ES HE sym (List.ofFn xs))

theorem sourceFormulaDSet (atoms : AtomDictionary parity s) (f : Formula)
    (hf : f.lower B.operators.length) {k : Nat} (ρ : Nat→Expr M k) :
    Def A P Q k (fun xs=>s.Eval ES HE f (fun j=>(ρ j).eval A xs)) := by
  induction f generalizing k with
  | arith sym args b =>
    let ts : Fin args.length→Expr M k := fun i=>sourceTermExpr parity s ρ args[i.val]
    have hd := Def.subst ts (atoms sym args.length)
    have he (xs : Fin k→M) :
        List.ofFn (fun i=>(ts i).eval A xs)=args.map (fun t=>s.termValue ES HE t (fun j=>(ρ j).eval A xs)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [ts,sourceTermExprRead parity s]
    cases b with
    | true=>exact hd.congr (fun xs=>by rw [he,s.evalArith])
    | false=>exact hd.neg.congr (fun xs=>by rw [he,s.evalArithNeg])
  | row i t b=>
    have hd := Def.subst (fun _ : Fin 1=>sourceTermExpr parity s ρ t) (rowDSetDef parity s i hf)
    cases b with
    | true=>exact hd.congr (fun xs=>by rw [sourceTermExprRead parity s,s.evalRow])
    | false=>exact hd.neg.congr (fun xs=>by rw [sourceTermExprRead parity s,s.evalRowNeg])
  | conj a b ia ib=>
    exact (Def.conj (ia hf.1 ρ) (ib hf.2 ρ)).congr (fun _=>(s.evalConj ES HE _ _ _).symm)
  | disj a b ia ib=>
    exact (Def.disj (ia hf.1 ρ) (ib hf.2 ρ)).congr (fun _=>(s.evalDisj ES HE _ _ _).symm)
  | all a ih=>
    exact (Def.all (ih hf (sourceExprLift parity s ρ))).congr (fun xs=>by
      rw [s.evalAll]
      apply forall_congr'
      intro v
      rw [sourceExprLiftRead parity s])
  | ex a ih=>
    exact (Def.ex (ih hf (sourceExprLift parity s ρ))).congr (fun xs=>by
      rw [s.evalEx]
      apply exists_congr
      intro v
      rw [sourceExprLiftRead parity s])

theorem sourceDefinableDSet (atoms : AtomDictionary parity s) {k : Nat} {F : (Fin k→M)→Prop}
    (d : D F) (h : d.formula.lower B.operators.length) : Def A P Q k F := by
  let ρ (i : Nat) : Expr M k := if hi:i<k then .at ⟨i,hi⟩ else .constant (d.params (i-k))
  apply (sourceFormulaDSet parity s atoms d.formula h ρ).congr
  intro xs
  have he : (fun j=>(ρ j).eval A xs)=s.envPrefix ES HE xs d.params := by
    funext j
    by_cases hj:j<k <;> simp [ρ,hj,Expr.eval,Seed.envPrefix]
  rw [he,d.exact]

#print axioms rowDSetDef
#print axioms sourceFormulaDSet
#print axioms sourceDefinableDSet
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
