import FiniteOrderAnalysis.ArithmeticGraph.SigmaCollection

/-! Literal Π2 syntax in the original numerical language:
one universal seed, existential stage and common witness bound,
then a matrix with only bounded quantifiers. -/
namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section

def graphRecipe (p : PR 2) :
    SigmaProof (graph p (fun i=>CT.var i) (.succ .zero : CT 2)) :=
  graphSigma p _ _

def boundedMatrix (p : PR 2) : CF 3 :=
  (graphRecipe p).bound Fin.succ (.var 0)

theorem boundedMatrixShape (p : PR 2) : BoundedShape (boundedMatrix p) :=
  (graphRecipe p).bounded _ _

def literalPi2Syntax (p : PR 2) : CF 0 := .all (.ex (.ex (boundedMatrix p)))
def literalPi2 (p : PR 2) : Fm := (literalPi2Syntax p).raw Fin.elim0

theorem literalPi2Arithmetic (p : PR 2) : ArithmeticOnly (literalPi2 p) :=
  CF.rawArithmetic _ _

theorem literalPi2Wf {k : Nat} (h : 2≤k) (p : PR 2) :
    (literalPi2 p).wf (Ctx.empty k)=true := by
  apply CF.wf
  · simp [Ctx.allows,Ctx.empty,SortTy.level];omega
  · intro i;exact Fin.elim0 i

theorem normalizedMatrixTruth (B : Base) (p : PR 2) (b n : Q B) :
    (∃ cap : Q B, (boundedMatrix p).holds (addArg cap (addArg n (addArg b Fin.elim0)))) ↔
    eval B p (addArg n (addArg b Fin.elim0))=S 0 := by
  have h (cap : Q B) :
      (boundedMatrix p).holds (addArg cap (addArg n (addArg b Fin.elim0))) ↔
      (graphRecipe p).bMeaning (addArg n (addArg b Fin.elim0)) cap := by
    exact (graphRecipe p).boundHolds Fin.succ (.var 0) _
  rw [exists_congr h,←(graphRecipe p).boundIff]
  exact graphExact (B:=B) p (fun i=>CT.var i) (.succ .zero) _

theorem literalPi2Truth (B : Base) (p : PR 2) :
    B.table.truth (literalPi2 p) ↔ ∀ b : Q B, ∃ n : Q B,
      eval B p (addArg n (addArg b Fin.elim0))=S 0 := by
  unfold literalPi2
  rw [CF.truthExact]
  simp only [literalPi2Syntax,CF.holds]
  have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
  rw [emp]
  apply forall_congr'
  intro b
  apply exists_congr
  intro n
  exact normalizedMatrixTruth B p b n

theorem literalSameTruth {k : Nat} (hk : 2≤k) (p : PR 2) (M : Henkin k) :
    M.truth (literalPi2 p) ↔ M.truth (representedSentence p) :=
  (literalPi2Truth ⟨k,hk,M⟩ p).trans ((representedTruth ⟨k,hk,M⟩ p).symm)

theorem literalEquivalentProvability {k : Nat} (h : 2≤k) (p : PR 2) :
    (∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[literalPi2 p]⟩) ↔
    (∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[representedSentence p]⟩) := by
  rw [iffHenkin (literalPi2Wf h p),iffHenkin (representedWf h p)]
  exact forall_congr' (literalSameTruth h p)

theorem literalIffDerives {k : Nat} (h : 2≤k) (p : PR 2) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[Fm.iff (literalPi2 p) (representedSentence p)]⟩ := by
  have hw : (Fm.iff (literalPi2 p) (representedSentence p)).wf (Ctx.empty k)=true := by
    simp [Fm.iff,Fm.wf,literalPi2Wf h,representedWf h]
  apply (iffHenkin hw).mpr
  intro M
  have t := literalSameTruth h p M
  exact (Says.conj (Says.arr (.same _) (.same _)) (Says.arr (.same _) (.same _))
    ⟨_,by simp [Ctx.empty],hw⟩).mpr ⟨t.mp,t.mpr⟩

#print axioms boundedMatrixShape
#print axioms literalPi2Truth
#print axioms literalEquivalentProvability
#print axioms literalIffDerives
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax

