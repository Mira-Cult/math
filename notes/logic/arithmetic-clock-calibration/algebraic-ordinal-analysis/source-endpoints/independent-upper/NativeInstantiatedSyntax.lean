import NativeChurchAdequacy
import NativeLongAskSyntax
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def kindInst : Kind → Q B
  | .star => Aperture.PRA.Z
  | .arr a b => ctor2 (kindInst a) (kindInst b) 1

def tyInst (ρ : Nat → Q B) (d : Nat) : Ty → Q B
  | .var i => if i < d then varN (Aperture.PRA.lit i) else ρ (i-d)
  | .arr a b => ctor2 (tyInst ρ d a) (tyInst ρ d b) 1
  | .all k b => ctor2 (kindInst k) (tyInst ρ (d+1) b) 2
  | .lam k b => ctor2 (kindInst k) (tyInst ρ (d+1) b) 3
  | .app f a => ctor2 (tyInst ρ d f) (tyInst ρ d a) 4

def tmInst (ρ σ : Nat → Q B) (d e : Nat) : NativeLongAsk.Term → Q B
  | .var i => if i < d then varN (Aperture.PRA.lit i) else σ (i-d)
  | .lam a b => ctor2 (tyInst ρ e a) (tmInst ρ σ (d+1) e b) 1
  | .app f a => appN (tmInst ρ σ d e f) (tmInst ρ σ d e a)
  | .gen k b => ctor2 (kindInst k) (tmInst ρ σ d (e+1) b) 3
  | .spec f a => ctor2 (tmInst ρ σ d e f) (tyInst ρ e a) 4
  | .ask t => askN (tmInst ρ σ d e t)

def TyEnv (ρ : Nat → Q B) := ∀ i, Canon .ty (ρ i) ∧ TyClosed (ρ i) Aperture.PRA.Z
def TmEnv (σ : Nat → Q B) := ∀ i, ClosedValue (σ i)
def extendEnv (v : Q B) (ρ : Nat → Q B) : Nat → Q B
  | 0 => v
  | i+1 => ρ i

theorem tyEnvExtend (ρ : Nat → Q B) (hρ : TyEnv ρ) (v : Q B)
    (hv : Canon .ty v ∧ TyClosed v Aperture.PRA.Z) : TyEnv (extendEnv v ρ) := by
  intro i; cases i with
  | zero => exact hv
  | succ i => exact hρ i

theorem tmEnvExtend (σ : Nat → Q B) (hσ : TmEnv σ) (v : Q B) (hv : ClosedValue v) :
    TmEnv (extendEnv v σ) := by
  intro i; cases i with
  | zero => exact hv
  | succ i => exact hσ i

theorem kindInstCanon (k : Kind) : Canon .kind (kindInst (B:=B) k) := by
  induction k with
  | star => exact canonKindStar
  | arr a b ha hb =>
    exact canonCtor2 .kind (.ref .kind) (.ref .kind) _ _ 1 (by simp [synPatterns]) ha hb

theorem tyInstCanon (ρ : Nat → Q B) (hρ : TyEnv ρ) (t : Ty) (d : Nat) : Canon .ty (tyInst ρ d t) := by
  induction t generalizing d with
  | var i =>
    unfold tyInst; split
    · exact canonTyVar _
    · exact (hρ _).1
  | arr a b ha hb => exact canonTyArrow _ _ (ha _) (hb _)
  | all k b hb => exact canonTyAll _ _ (kindInstCanon _) (hb _)
  | lam k b hb => exact canonTyLam _ _ (kindInstCanon _) (hb _)
  | app f a hf ha => exact canonTyApp _ _ (hf _) (ha _)

theorem litModelLe (i d : Nat) (h : i ≤ d) :
    (Aperture.PRA.lit i : Q B) ≤ Aperture.PRA.lit d := by
  apply (praLeBridge _ _).mp
  induction d generalizing i with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact Aperture.PRA.leR _
  | succ d ih =>
    by_cases eq : i=d+1
    · subst i; exact Aperture.PRA.leR _
    · exact Aperture.PRA.leTrans (ih i (by omega)) (Aperture.PRA.leStep _)

theorem litModelLt (i d : Nat) (h : i < d) :
    (Aperture.PRA.lit i : Q B) <ₚ Aperture.PRA.lit d :=
  (praLeBridge _ _).mpr (litModelLe (i+1) d (by omega))

theorem tyClosedMonotone (t e e' : Q B) (h : e ≤ e') (hc : TyClosed t e) :
    TyClosed t e' := fun d hd => hc d (modelLeTrans h hd)

theorem tyInstClosed (ρ : Nat → Q B) (hρ : TyEnv ρ) (t : Ty) (d : Nat) :
    TyClosed (tyInst ρ d t) (Aperture.PRA.lit d) := by
  induction t generalizing d with
  | var i =>
    unfold tyInst
    split
    · rename_i h
      exact closedTyVar _ _ (litModelLt i d h)
    · exact tyClosedMonotone _ _ _ (zeroLe _) (hρ _).2
  | arr a b ha hb => exact closedTyBinary 1 (.inl rfl) _ _ _ (ha _) (hb _)
  | all k b hb => exact closedTyBinder 2 (.inl rfl) _ _ _ (hb _)
  | lam k b hb => exact closedTyBinder 3 (.inr rfl) _ _ _ (hb _)
  | app f a hf ha => exact closedTyBinary 4 (.inr rfl) _ _ _ (hf _) (ha _)

theorem tmInstCanon (ρ σ : Nat → Q B) (hρ : TyEnv ρ) (hσ : TmEnv σ) (t : NativeLongAsk.Term) (d e : Nat) :
    Canon .term (tmInst ρ σ d e t) := by
  induction t generalizing d e with
  | var i =>
    unfold tmInst; split
    · exact canonTermVar _
    · exact (hσ _).1.1
  | lam a b hb => exact canonTermLam _ _ (tyInstCanon ρ hρ a e) (hb _ _)
  | app f a hf ha => exact canonTermApp _ _ (hf _ _) (ha _ _)
  | gen k b hb => exact canonTermGen _ _ (kindInstCanon _) (hb _ _)
  | spec f a hf => exact canonTermSpec _ _ (hf _ _) (tyInstCanon ρ hρ a e)
  | ask f hf => exact canonTermAsk _ (hf _ _)

theorem tmInstClosed (ρ σ : Nat → Q B) (hρ : TyEnv ρ) (hσ : TmEnv σ) (t : NativeLongAsk.Term) (d e : Nat) :
    TmClosed (tmInst ρ σ d e t) (Aperture.PRA.lit d) (Aperture.PRA.lit e) := by
  induction t generalizing d e with
  | var i =>
    unfold tmInst; split
    · rename_i h
      exact closedTmVar _ _ _ (litModelLt i d h)
    · exact closedTmMonotone _ _ _ _ _ (zeroLe _) (zeroLe _) (hσ _).2
  | lam a b hb => exact closedTmLam _ _ _ _ (tyInstClosed ρ hρ a e) (hb _ _)
  | app f a hf ha => exact closedTmApp _ _ _ _ (hf _ _) (ha _ _)
  | gen k b hb => exact closedTmGen _ _ _ _ (hb _ _)
  | spec f a hf => exact closedTmSpec _ _ _ _ (hf _ _) (tyInstClosed ρ hρ a e)
  | ask f hf => exact closedTmAsk _ _ _ (hf _ _)

#print axioms tyInstClosed
#print axioms tmInstClosed
end
end NativeLongAsk.FinitePlan.Numeric
