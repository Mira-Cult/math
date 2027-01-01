import GradedClockReflection.AbsoluteThreshold
import OrdinalAnalysis.ReflectionGrowth
import OrdinalAnalysis.Adapters

/-! Intrinsic finite-order Stock progression for the independent
numerical Pi1 fragment of universal PR nonacceptance sentences.
The literal consistency sentence is an exact representative of
uniform reflection for this specific fragment, not full reflection
for arbitrary higher-order or Pi2 sentences. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace GradedClockReflection.Pi1Progression
open OrdinalAnalysis Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.Names
open Aperture.Graded.PrimitiveDescent
open StockProvability.Representation StockProvability.Logic
open GradedClockReflection.Matrix GradedClockReflection.StockUpper
noncomputable section

def provable (g : Nat) (f : Fm) : Prop :=
  ∃ p : Pf, infer (Ctx.empty (g+2)) p = some ⟨[],[f]⟩
def fragment (f : Fm) : Prop := ∃ q : PR 1, f = noAccept q
def truth (f : Fm) : Prop := Aperture.Model.holds Aperture.Model.initial f
def reflection (g : Nat) : Fm := noAccept (NativeLower.checker g)

theorem noAcceptMeaning (q : PR 1) (ρ : Aperture.Model.Env) :
    Aperture.Model.holds ρ (noAccept q) ↔ ∀ n, unary q n ≠ 1 := by
  rw [noAccept, Aperture.Model.allN (Aperture.Model.negate (Aperture.Model.represent q _ _)) ρ]
  change (∀ n, ¬ holds (Aperture.Formula.push n (ρ .nat)) (ρ .real)
      (represent q (terms (.var 0) Fin.elim0) (.succ .zero))) ↔ _
  apply forall_congr'
  intro n
  rw [Aperture.Formula.correct]
  change ¬ (1 = q.eval (vals (Aperture.Formula.push n (ρ .nat)) (terms (.var 0) Fin.elim0))) ↔ _
  have eq : vals (Aperture.Formula.push n (ρ .nat)) (terms (.var 0) Fin.elim0) = cons n Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [eq]
  exact not_congr eq_comm

theorem checkerExact (g : Nat) :
    (∃ n, unary (NativeLower.checker g) n = 1) ↔
      Prov (StockProvability.Checker.contradiction g) := by
  constructor
  · rintro ⟨n,h⟩
    rw [NativeLower.checker,DescentReview.Q.accepts_iff,
      Aperture.Code.constEq,Walk.argE] at h
    obtain ⟨p,_,hp⟩ := (DescentReview.Read.check_ok _ _ _).mp h
    exact ⟨p,hp⟩
  · intro h
    obtain ⟨p,hp⟩ := h
    exact ⟨Walk.proof p,StockProvability.Checker.checked g
      (StockProvability.Checker.contradiction g) p hp⟩

theorem consistencyMeaning (g : Nat) :
    truth (reflection g) ↔ ¬ Prov (StockProvability.Checker.contradiction g) := by
  unfold truth reflection
  rw [noAcceptMeaning,←checkerExact]
  exact ⟨fun h ⟨n,hn⟩=>h n hn,fun h n hn=>h ⟨n,hn⟩⟩

/-- An actual false numerical Pi1 sentence has a numerical
counterexample that can be read in every source Henkin model. This
derives a contradiction from a proof of it, without source soundness
or consistency as an additional premise. -/
theorem falseUniversal (g : Nat) (q : PR 1) (n : Nat)
    (hn : unary q n = 1) (pf : provable g (noAccept q)) :
    Prov (StockProvability.Checker.contradiction g) := by
  let a : Sentence (g+2) := ⟨noAccept q,noAcceptWf (by omega) q⟩
  have hpf : Prov a := pf
  apply truthProv
  intro M
  have bad := (noAcceptSays M (by omega) q).mp (provTruth hpf M)
      (Aperture.Names.numeral n)
  have he := agrees M (by omega) q (Aperture.Bridge.cons n Fin.elim0)
  change Graph M q (quoteVec (Aperture.Bridge.cons n Fin.elim0))
    (Aperture.Names.numeral (unary q n)) at he
  rw [hn,quoteCons] at he
  have ez : quoteVec (Fin.elim0 : Fin 0 → Nat) = Fin.elim0 :=
    funext (fun i=>Fin.elim0 i)
  rw [ez] at he
  exact False.elim (bad he)

theorem contradictionProvesUniversal (g : Nat) (q : PR 1)
    (h : Prov (StockProvability.Checker.contradiction g)) : provable g (noAccept q) := by
  let a : Sentence (g+2) := ⟨noAccept q,noAcceptWf (by omega) q⟩
  have hh : Prov a := truthProv fun M =>
    False.elim (StockProvability.DiagonalSemantics.noContradiction g M (provTruth h M))
  exact hh

theorem meaning (g : Nat) :
    truth (reflection g) ↔ UniformReflection (provable g) fragment truth := by
  rw [consistencyMeaning]
  constructor
  · intro consistent f hf hp
    obtain ⟨q,rfl⟩ := hf
    apply (noAcceptMeaning q Aperture.Model.initial).mpr
    intro n hn
    exact consistent (falseUniversal g q n hn hp)
  · intro uniform h
    let q : PR 1 := constant 1
    have pf := contradictionProvesUniversal g q h
    have t := uniform (noAccept q) ⟨q,rfl⟩ pf
    exact (noAcceptMeaning q Aperture.Model.initial).mp t 0 (Aperture.Code.constEq 1 0)

theorem monotone {i j : Nat} (h : i ≤ j) (f : Fm) :
    provable i f → provable j f := by
  rintro ⟨p,hp⟩
  exact ⟨p,Support.liftCheck hp (by omega)⟩

theorem promotesNext (g : Nat) : provable (g+1) (reflection g) := by
  let a : Sentence (g+3) := ⟨sentence (gradeMatrix g),sentenceWf (by omega) _⟩
  let b : Sentence (g+3) := ⟨reflection g,noAcceptWf (by omega) _⟩
  have ha : Prov a := nextSort g
  have hab : Prov (implies a b) := NativeLower.nativeImplicationStock (by omega) g
  exact StockProvability.Logic.mp ha hab

theorem progression : Capability.Strength.ReflectionProgression Nat.lt provable fragment truth reflection where
  meaning := meaning
  monotone _ _ h := monotone (Nat.le_of_lt h)
  promotes i _ h := monotone h _ (promotesNext i)

theorem notSame (g : Nat) : ¬ provable g (reflection g) :=
  StockProvability.ModelTransfer.second g (StockProvability.ModusPonens.mpLaw g)
    (StockProvability.DerivabilityD3.positiveLaw g) (StockProvability.Diagonal.diagonalActual g)
    (StockProvability.StandardConsistency.consistent g)

theorem strictInclusion {i j : Nat} (h : i < j) :
    (∀ f, provable i f → provable j f) ∧ ∃ f, provable j f ∧ ¬ provable i f :=
  ⟨progression.monotone i j h,reflection i,progression.promotes i j h,notSame i⟩

/-- This is the actual Stock finite-grade scope, distinct from the
canonical ACA0 reflection-extension comparator. -/
structure ProfileData where
  proven : Nat → Fm → Prop
  reflected : Nat → Fm

def profileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"Z_k, k≥2", "intrinsic finite-grade Stock numerical Pi1 reflection", none⟩

def profile : OrdinalAnalysis.Adapters.Profile profileKey ProfileData :=
  ⟨⟨provable,reflection⟩⟩

@[instance_reducible] def progressionWitness :
    OrdinalAnalysis.Adapters.Provides profile (fun a =>
      Capability.Strength.ReflectionProgression Nat.lt a.proven fragment truth a.reflected) :=
  OrdinalAnalysis.Adapters.provide profile _ progression

#print axioms noAcceptMeaning
#print axioms checkerExact
#print axioms consistencyMeaning
#print axioms falseUniversal
#print axioms contradictionProvesUniversal
#print axioms meaning
#print axioms promotesNext
#print axioms progression
#print axioms notSame
#print axioms strictInclusion
#print axioms progressionWitness
end
end GradedClockReflection.Pi1Progression
