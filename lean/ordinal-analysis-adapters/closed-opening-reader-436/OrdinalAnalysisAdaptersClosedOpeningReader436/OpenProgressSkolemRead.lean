import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemScope
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA PRSource UniformHenkin
open ND (envEvalOracle pathLookupPR)
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemRead : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemRead : Model M := modelPRA parity s

def vec2 (a b : M) : Fin 2→M := Fin.cases a (fun _=>b)
def vec3 (a b c : M) : Fin 3→M := Fin.cases a (fun j=>Fin.cases b (fun _=>c) j)

theorem graph2Read (i : Nat) (X : M→Prop) (p : PR 2) (a b t : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (graphAtom p [a,b] t) ρ ↔
    s.termValue ES HE t ρ=modelEval parity s p (vec2 parity s (s.termValue ES HE a ρ) (s.termValue ES HE b ρ)) := by
  apply evalWithGraph
  simp [vec2,List.ofFn_succ]

theorem graph3Read (i : Nat) (X : M→Prop) (p : PR 3) (a b c t : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (graphAtom p [a,b,c] t) ρ ↔
    s.termValue ES HE t ρ=modelEval parity s p
      (vec3 parity s (s.termValue ES HE a ρ) (s.termValue ES HE b ρ) (s.termValue ES HE c ρ)) := by
  apply evalWithGraph
  simp [vec3,List.ofFn_succ]

def oneM : M := s.mkTerm ES HE (.num 1)
def zeroM : M := s.mkTerm ES HE (.num 0)
def bitsAt (g : M) (a : M) : Prop :=
  oneM parity s=modelEval parity s bitLookupPR (vec2 parity s g a)

def modelValid (i : Nat) (p : Prenex.Form) (g z : M) : Prop :=
  (∀ a, oneM parity s=modelEval parity s bitDuePR (vec2 parity s a g) →
    zeroM parity s=modelEval parity s pathLookupPR (vec2 parity s g a) ∨
    oneM parity s=modelEval parity s pathLookupPR (vec2 parity s g a)) ∧
  (∀ u, oneM parity s=modelEval parity s (readyPR i p) (vec3 parity s g u z) →
    s.evalWith ES HE i (bitsAt parity s g) p.matrix
      (decodedEnv parity s (modelEval parity s (assignment p.quantifiers).env (vec3 parity s g u z))))

theorem validWordRead (i : Nat) (p : Prenex.Form) (X : M→Prop) (ρ : Nat→M) :
    s.evalWith ES HE i X (validWord i p) ρ ↔ modelValid parity s i p (ρ 0) (ρ 1) := by
  unfold validWord modelValid
  simp only [Seed.evalWith]
  -- Keep the original finite relational guards and evaluate them by graph parity.
  apply and_congr
  · apply forall_congr'
    intro a
    change (s.evalWith ES HE i X (graphAtom bitDuePR [.var 0,.var 1] (.num 1)).neg (Seed.bindEnv a ρ) ∨
      s.evalWith ES HE i X (graphAtom pathLookupPR [.var 1,.var 0] (.num 0)) (Seed.bindEnv a ρ) ∨
      s.evalWith ES HE i X (graphAtom pathLookupPR [.var 1,.var 0] (.num 1)) (Seed.bindEnv a ρ)) ↔ _
    rw [evalWithNeg,graph2Read,graph2Read,graph2Read]
    simp only [s.termValueVar,s.termValueNum,Seed.bindEnv,oneM,zeroM]
    exact ⟨fun h ha=>h.resolve_left (fun hn=>hn ha),fun h=>Classical.em _ |>.elim (fun ha=>Or.inr (h ha)) Or.inl⟩
  · apply forall_congr'
    intro u
    change (s.evalWith ES HE i X (graphAtom (readyPR i p) [.var 1,.var 0,.var 2] (.num 1)).neg (Seed.bindEnv u ρ) ∨
      ∃ e,s.evalWith ES HE i X (graphBody (assignment p.quantifiers).env [.var 1,.var 0,.var 2]) (Seed.bindEnv e (Seed.bindEnv u ρ)) ∧
        s.evalWith ES HE i X (envEvalOracle p.matrix i (graphAtom bitLookupPR [.var 3,.var 0] (.num 1)) (.var 0))
          (Seed.bindEnv e (Seed.bindEnv u ρ))) ↔ _
    rw [evalWithNeg,graph3Read]
    simp only [s.termValueNum,s.termValueVar,Seed.bindEnv,oneM]
    have hg (e : M) : s.evalWith ES HE i X (graphBody (assignment p.quantifiers).env [.var 1,.var 0,.var 2])
        (Seed.bindEnv e (Seed.bindEnv u ρ)) ↔
        e=modelEval parity s (assignment p.quantifiers).env (vec3 parity s (ρ 0) u (ρ 1)) := by
      change s.evalWith ES HE i X
          (graphAtom (assignment p.quantifiers).env [.var 2,.var 1,.var 3] (.var 0))
          (Seed.bindEnv e (Seed.bindEnv u ρ)) ↔ _
      rw [graph3Read]
      simp only [s.termValueVar,Seed.bindEnv]
    have hb (e : M) : s.evalWith ES HE i X
        (envEvalOracle p.matrix i (graphAtom bitLookupPR [.var 3,.var 0] (.num 1)) (.var 0))
        (Seed.bindEnv e (Seed.bindEnv u ρ)) ↔
        s.evalWith ES HE i (bitsAt parity s (ρ 0)) p.matrix (decodedEnv parity s e) := by
      rw [envEvalOracleRead,s.termValueVar]
      apply s.evalWithCongr
      intro x
      rw [graph2Read]
      simp only [bitsAt,oneM,s.termValueNum,s.termValueVar,Seed.bindEnv]
    simp only [hg,hb,exists_eq_left]
    exact ⟨fun h ha=>h.resolve_left (fun hn=>hn ha),fun h=>Classical.em _ |>.elim (fun ha=>Or.inr (h ha)) Or.inl⟩

#print axioms validWordRead
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
