import GradedClockReflection.StockUpper
import FiniteOrderAnalysis.Internal.ApertureBasalCalibration

/-! Controlled driver with the original public fixed-width history
recognizer. The numerical update and seed stay exactly the same. -/
namespace GradedClockReflection.Width
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics Aperture.PRA Aperture.Graded
open Aperture.Graded.PrimitiveDescent.Encoded
open GradedClockReflection.Driver GradedClockReflection.Matrix
open GradedClockReflection.Henkin GradedClockReflection.StockUpper
open Z3Source Z3Source.Diagram

def widthTest (g d : Nat) : PR 2 := Aperture.Code.one (Aperture.Graded.Code.legalCode g d) bareDigits
def rejectWidth (g d : Nat) : PR 2 :=
  Aperture.Code.eqIf (widthTest g d) .zero (Aperture.Code.constant 1) .zero
def widthMatrix (g d : Nat) : PR 2 :=
  Aperture.Code.eqIf (Aperture.Code.one Aperture.Code.first (.proj 1))
    (Aperture.Code.constant d)
    (Aperture.Code.eqIf (Aperture.Code.one Aperture.Code.first
        (Aperture.Code.one Aperture.Code.second (.proj 1))) (Aperture.Code.constant g)
      (rejectWidth g d) (Aperture.Code.constant 1))
    (Aperture.Code.constant 1)

theorem fixedTestExact (g d b n : Nat) (hd : (Aperture.Batch.decode b).1=d) :
    Aperture.Bridge.test (widthTest g d) n b =
      Aperture.Code.unary (Wide.legalCode g) (fixedAddress b n) := by
  unfold widthTest Aperture.Bridge.test
  rw [Aperture.Code.runOne,Aperture.Graded.Code.legalCodeExact,Wide.legalCodeExact,addressWord,hd]
  rw [show Aperture.KB.valid (Wide.board g) (d::forwardWord b n)=
      Aperture.KB.valid (Aperture.Graded.cap g d true) (forwardWord b n) from rfl]
  rw [Aperture.Graded.Code.legalExact g d Aperture.Graded.start (Aperture.Graded.accessible (Aperture.Graded.clockStops g d))]
  rfl

theorem widthExact (g d b n : Nat) :
    Aperture.Bridge.test (widthMatrix g d) n b=1 ↔
      (Aperture.Batch.decode b).1≠d ∨ seedGrade b≠g ∨ ¬passes g b n := by
  unfold widthMatrix
  simp only [Aperture.Bridge.test,Aperture.Code.runEq,Aperture.Code.runOne,Aperture.Code.runFirst,
    Aperture.Code.runSecond,Aperture.Code.runConstant]
  change (if (Aperture.Batch.decode b).1=d then if seedGrade b=g then
    Aperture.Bridge.test (rejectWidth g d) n b else 1 else 1)=1 ↔ _
  by_cases hd : (Aperture.Batch.decode b).1=d
  · by_cases hg : seedGrade b=g
    · simp only [hd,hg,ite_true,ne_eq,eq_self,not_true_eq_false,false_or]
      unfold rejectWidth
      rw [Aperture.Bridge.test,Aperture.Code.runEq,Aperture.Code.runConstant]
      change (if Aperture.Bridge.test (widthTest g d) n b=0 then 1 else 0)=1 ↔ ¬passes g b n
      rw [fixedTestExact g d b n hd]
      unfold passes
      rw [Wide.legalCodeExact]
      cases Aperture.KB.valid (Wide.board g) (Aperture.KB.unpack (fixedAddress b n)) <;> decide
    · simp [hd,hg]
  · simp [hd]

theorem comparedWords {M : Type} [Ops M] [Model M] (b n : M) :
    at2 Aperture.Code.compareWords (at2 bareDigits (Aperture.PRA.S n) b) (at2 bareDigits n b)=O := by
  rw [bareAt,bareAt]
  apply skipSuccess (a:=History.event reverseDigits b n) (u:=Z) (i:=n)
  · exact History.skipTrace (privateTrace b) n
  · exact leTrans (leStep _) (History.enough (privateTrace b) (Aperture.PRA.S n))

theorem fixedLegalStep {M : Type} [Ops M] [Model M] (g d : Nat) (b n : M)
    (h : at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits n b)=O)
    (h' : at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits (Aperture.PRA.S n) b)=O) :
    at2 (Aperture.Graded.Code.program g d) (at2 bareDigits (Aperture.PRA.S n) b) (at2 bareDigits n b)=O := by
  unfold at2 Aperture.Graded.Code.program
  simp only [pra_eval]
  unfold at2 at h h'
  rw [h',h]
  simp only [O,condS]
  exact comparedWords b n

theorem internalFixed (B : Base) (g d : Nat) (hp : Terminates B.table (Aperture.Graded.Code.program g d))
    (b : Q B) : ∃ n : Q B, at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits n b)≠O := by
  apply Classical.byContradiction
  intro hn
  have all (n : Q B) : at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits n b)=O :=
    Classical.byContradiction (fun no=>hn ⟨n,no⟩)
  exact noDefinableDescent B _ bareDigits hp b (fun i=>fixedLegalStep g d b i (all i) (all (Aperture.PRA.S i)))

theorem liveBit {M : Type} [Ops M] [Model M] (x : M) :
    at1 Aperture.Code.liveTest x=Z ∨ at1 Aperture.Code.liveTest x=O := by
  unfold at1 Aperture.Code.liveTest
  simp only [pra_eval]
  by_cases h : G x=Z
  · rw [h,condZ]; exact Or.inl rfl
  · rw [condNZ h]; exact Or.inr rfl

theorem fixedBit {M : Type} [Ops M] [Model M] (g d : Nat) (x : M) :
    at1 (Aperture.Graded.Code.legalCode g d) x=Z ∨ at1 (Aperture.Graded.Code.legalCode g d) x=O := by
  unfold at1 Aperture.Graded.Code.legalCode
  rw [oneE]
  exact liveBit _

theorem widthOne {M : Type} [Ops M] [Model M] (g d : Nat) (b n : M)
    (h : at1 (Aperture.Graded.Code.legalCode g d) (at2 bareDigits n b)≠O) :
    at2 (widthMatrix g d) n b=O := by
  have hz := (fixedBit g d (at2 bareDigits n b)).resolve_right h
  unfold at2 widthMatrix
  by_cases hd : F b=Aperture.PRA.lit d
  · rw [eqIfSame]
    · by_cases hg : F (G b)=Aperture.PRA.lit g
      · rw [eqIfSame]
        · unfold rejectWidth
          rw [eqIfSame]
          · rw [constE]; rfl
          · unfold widthTest
            rw [oneE,Equations.zero]
            exact hz
        · simpa only [pra_eval] using hg
      · rw [eqIfDiff]
        · rw [constE]; rfl
        · simpa only [pra_eval] using hg
    · simpa only [pra_eval] using hd
  · rw [eqIfDiff]
    · rw [constE]; rfl
    · simpa only [pra_eval] using hd

theorem sameSort (g d : Nat) :
    ∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[sentence (widthMatrix g d)]⟩ := by
  apply (iffHenkin (sentenceWf (by omega) _)).mpr
  intro M
  let B : Base := ⟨g+2,by omega,M⟩
  have hp : Terminates M (Aperture.Graded.Code.program g d) :=
    (iffStock _ (by omega)).mp (Aperture.Names.Mixed.Numerics.BasalColours.Machine.checked g d) M
  apply (sentenceSays M (by omega) _).mpr
  intro b
  obtain ⟨n,hn⟩ := internalFixed B g d hp (Numerics.lit B b)
  refine ⟨raw n,?_⟩
  apply (correct (B:=B)).mpr
  rw [liftArgs,liftArgs,lit_raw]
  have e : (Numerics.lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
  rw [e]
  change at2 (widthMatrix g d) n (Numerics.lit B b)=Numerics.lit B (.succ .zero)
  rw [lit_next,lit_zero,←praZero B,←praSucc]
  exact widthOne g d _ _ hn

#print axioms widthExact
#print axioms sameSort
end GradedClockReflection.Width
