import ControlledReflectionCapabilities.GradePi1Reflection
import FiniteOrderAnalysis.ArithmeticGraph.NormalizedPi2

/-! Literal universal arithmetic Pi1 matrix, obtained from the actual
PR graph's verified common bound, rather than its least-set encoding. -/
namespace GradedClockReflection.Pi1Progression.Literal
open OrdinalAnalysis Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names.Mixed.Numerics
open Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open StockProvability.Representation StockProvability.Logic
noncomputable section

def graphRecipe (q : PR 1) :
    SigmaProof (graph q (fun i=>CT.var i) (.succ .zero : CT 1)) :=
  graphSigma q _ _

def boundedMatrix (q : PR 1) : CF 2 :=
  (graphRecipe q).bound Fin.succ (.var 0)

theorem boundedMatrixShape (q : PR 1) : BoundedShape (boundedMatrix q) :=
  (graphRecipe q).bounded _ _

def syntaxPi1 (q : PR 1) : CF 0 := .all (.all (.neg (boundedMatrix q)))

def literalPi1 (q : PR 1) : Fm := (syntaxPi1 q).raw Fin.elim0

theorem arithmeticOnly (q : PR 1) : ArithmeticOnly (literalPi1 q) :=
  CF.rawArithmetic _ _

theorem literalWf {k : Nat} (hk : 2≤k) (q : PR 1) :
    (literalPi1 q).wf (Ctx.empty k)=true := by
  apply CF.wf
  · simp [Ctx.allows,Ctx.empty,SortTy.level];omega
  · intro i;exact Fin.elim0 i

theorem matrixTruth (B : Base) (q : PR 1) (b : Q B) :
    (∃ cap : Q B, (boundedMatrix q).holds (addArg cap (addArg b Fin.elim0))) ↔
      eval B q (addArg b Fin.elim0)=S 0 := by
  have h (cap : Q B) : (boundedMatrix q).holds (addArg cap (addArg b Fin.elim0)) ↔
      (graphRecipe q).bMeaning (addArg b Fin.elim0) cap :=
    (graphRecipe q).boundHolds Fin.succ (.var 0) _
  rw [exists_congr h,←(graphRecipe q).boundIff]
  exact graphExact (B:=B) q (fun i=>CT.var i) (.succ .zero) _

theorem literalTruth (B : Base) (q : PR 1) :
    B.table.truth (literalPi1 q) ↔ ∀ b : Q B, eval B q (addArg b Fin.elim0) ≠ S 0 := by
  unfold literalPi1
  rw [CF.truthExact]
  simp only [syntaxPi1,CF.holds]
  have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
  rw [emp]
  apply forall_congr'
  intro b
  exact (not_exists).symm.trans (not_congr (matrixTruth B q b))

theorem representedTruth (B : Base) (q : PR 1) :
    B.table.truth (noAccept q) ↔ ∀ b : Q B, eval B q (addArg b Fin.elim0) ≠ S 0 := by
  rw [noAcceptSays B.table B.enough q]
  have eq (b : NumTm) :
      Aperture.Names.Graph B.table q (terms b Fin.elim0) (.succ .zero) ↔
      eval B q (addArg (lit B b) Fin.elim0) = S 0 := by
    rw [Aperture.Names.Mixed.Numerics.correct,liftArgs,lit_next,lit_zero]
    have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
    rw [emp]
  constructor
  · intro h b hb
    apply h (raw b)
    apply (eq _).mpr
    rwa [lit_raw]
  · intro h b hb
    exact h (lit B b) ((eq b).mp hb)

theorem sameTruth {k : Nat} (hk : 2≤k) (q : PR 1) (M : Henkin k) :
    M.truth (literalPi1 q) ↔ M.truth (noAccept q) :=
  (literalTruth ⟨k,hk,M⟩ q).trans ((representedTruth ⟨k,hk,M⟩ q).symm)

theorem equivalentProvability (g : Nat) (q : PR 1) :
    provable g (literalPi1 q) ↔ provable g (noAccept q) := by
  unfold provable
  rw [iffHenkin (literalWf (by omega : 2≤g+2) q),iffHenkin (noAcceptWf (by omega : 2≤g+2) q)]
  exact forall_congr' (sameTruth (by omega) q)

theorem literalIffDerives {k : Nat} (hk : 2≤k) (q : PR 1) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[Fm.iff (literalPi1 q) (noAccept q)]⟩ := by
  have hw : (Fm.iff (literalPi1 q) (noAccept q)).wf (Ctx.empty k)=true := by
    simp [Fm.iff,Fm.wf,literalWf hk,noAcceptWf hk]
  apply (iffHenkin hw).mpr
  intro M
  have t := sameTruth hk q M
  exact (Says.conj (Says.arr (.same _) (.same _)) (Says.arr (.same _) (.same _))
    ⟨_,by simp [Ctx.empty],hw⟩).mpr ⟨t.mp,t.mpr⟩

theorem standardMeaning (q : PR 1) (ρ : Aperture.Model.Env) :
    Aperture.Model.holds ρ (literalPi1 q) ↔ ∀ n, Aperture.Code.unary q n ≠ 1 := by
  obtain ⟨p,hp⟩ := literalIffDerives (k:=2) (by decide) q
  have h := Aperture.Model.singleton hp ρ
  have e : Aperture.Model.holds ρ (literalPi1 q) ↔ Aperture.Model.holds ρ (noAccept q) := ⟨h.1,h.2⟩
  exact e.trans (noAcceptMeaning q ρ)

def fragment (f : Fm) : Prop := ∃ q : PR 1, f = literalPi1 q
def reflection (g : Nat) : Fm := literalPi1 (NativeLower.checker g)

theorem meaning (g : Nat) :
    truth (reflection g) ↔ UniformReflection (provable g) fragment truth := by
  have e (q : PR 1) : truth (literalPi1 q) ↔ truth (noAccept q) :=
    (standardMeaning q Aperture.Model.initial).trans ((noAcceptMeaning q Aperture.Model.initial).symm)
  unfold reflection
  rw [e]
  change truth (Pi1Progression.reflection g) ↔ _
  rw [Pi1Progression.meaning]
  constructor
  · intro h f hf hp
    obtain ⟨q,rfl⟩ := hf
    exact (e q).mpr (h _ ⟨q,rfl⟩ ((equivalentProvability g q).mp hp))
  · intro h f hf hp
    obtain ⟨q,rfl⟩ := hf
    exact (e q).mp (h _ ⟨q,rfl⟩ ((equivalentProvability g q).mpr hp))

theorem progression : Capability.Strength.ReflectionProgression Nat.lt provable fragment truth reflection where
  meaning := meaning
  monotone _ _ h := monotone (Nat.le_of_lt h)
  promotes i j h := (equivalentProvability j _).mpr (Pi1Progression.progression.promotes i j h)

theorem notSame (g : Nat) : ¬ provable g (reflection g) :=
  fun h=>Pi1Progression.notSame g ((equivalentProvability g _).mp h)

theorem strictInclusion {i j : Nat} (h : i < j) :
    (∀ f, provable i f → provable j f) ∧ ∃ f, provable j f ∧ ¬ provable i f :=
  ⟨progression.monotone i j h,reflection i,progression.promotes i j h,notSame i⟩

def profileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"Z_k, k≥2", "intrinsic finite-grade Stock literal arithmetic Pi1 reflection", none⟩

def profile : OrdinalAnalysis.Adapters.Profile profileKey Pi1Progression.ProfileData :=
  ⟨⟨provable,reflection⟩⟩

@[instance_reducible] def progressionWitness :
    OrdinalAnalysis.Adapters.Provides profile (fun a =>
      Capability.Strength.ReflectionProgression Nat.lt a.proven fragment truth a.reflected) :=
  OrdinalAnalysis.Adapters.provide profile _ progression

#print axioms boundedMatrixShape
#print axioms arithmeticOnly
#print axioms literalIffDerives
#print axioms standardMeaning
#print axioms meaning
#print axioms progression
#print axioms notSame
#print axioms strictInclusion
#print axioms progressionWitness
end
end GradedClockReflection.Pi1Progression.Literal
