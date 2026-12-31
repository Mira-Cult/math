import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighTySub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (CTy)
open NativeQuery.NativeSelectedSemantics

def highLexSub (b f j : Term) : Nat→Term :=
  Term.upSub (fun i=>((env [j,f,b] i).tyRen (·+1)).tyRen (·+1))
def highLexPack (g : Nat) (b f j : Term) : Term :=
  (highPackTemplate g).sub (Term.upSub (highLexSub b f j))
def highAtW (g : Nat) (c b f j : Term) : Term :=
  rawWAbstract (rawHighAt (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift f) (lexShift j) (lexShift c) (highLexPack g b f j))

theorem lexShiftClosedSub {g : Nat} (c : Tm g [] [] CTy) (s : Nat→Term) :
    (lexShift c.term).sub s=lexShift c.term := by
  let t:=(c.weakType .star).weakType .star
  change (t.term.ren (·+1)).sub s=t.term.ren (·+1)
  rw [closedTmRen t,closedTmSub t]

theorem rawHighApply {g : Nat} (c : Tm g [] [] CTy) (b f j : Term) (hb : Value b) (hf : Value f) (hj : Value j) :
    Silent (.app (.app (.app (collapseHigh c).term b) f) j) (highAtW g c.term b f j) := by
  rw [collapseHighRaw]
  rw [closedTmRen c,closedTmRen c,closedTmRen c]
  rw [rawHighBodyExact]
  have e:=telescopePending [CN,HighF,CN] [b,f,j] [b,f,j]
    (rawWAbstract (rawHighAt (.var 1) (.var 0) (.var 0) (.var 3) (.var 2) (.var 1) (lexShift c.term) (highPackTemplate g))) rfl
    (EvalFields.cons (.refl _) hb (.cons (.refl _) hf (.cons (.refl _) hj .nil)))
  simp only [apps,lams,rawWAbstract,Term.sub,rawHighAtSub,List.reverse_cons,List.reverse_nil,List.nil_append] at e ⊢
  change Silent _ (rawWAbstract (rawHighAt (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift f) (lexShift j)
    ((lexShift c.term).sub (highLexSub b f j)) (highLexPack g b f j))) at e
  rw [lexShiftClosedSub c] at e
  exact e

def highPendingPack (g : Nat) (b f j m : Term) : Term :=
  ((highLexPack g b f j).tySub (lexTypes PL L)).sub (Term.upSub (pop m))
def highInputPack (g : Nat) (b f j m p : Term) : Term := (highPendingPack g b f j m).plug p

theorem highAtWApply (g : Nat) (c b f j m : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (highAtW g c b f j) m) (rawHighAt PL L m b f j c (highPendingPack g b f j m)) := by
  let body:=rawHighAt (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift f) (lexShift j) (lexShift c) (highLexPack g b f j)
  refine silentTrans (lexicalSilent body PL L m hm) ?_
  have e:=termTyPlugTwice body PL L
  apply (congrArg (fun t : Term=>Silent (t.plug m) (rawHighAt PL L m b f j c (highPendingPack g b f j m))) e).mpr
  dsimp only [body]
  change Silent (((rawHighAt (.var 1) (.var 0) (.var 0) (lexShift b) (lexShift f) (lexShift j) (lexShift c) (highLexPack g b f j)).tySub (lexTypes PL L)).plug m) _
  rw [rawHighAtTySub]
  simp only [lexShiftTySub]
  unfold Term.plug
  simp only [rawHighAtSub,termSubRen,termSubId]
  exact .refl _

theorem retainCallbackApply (m f j p z : Term) (hz : Value z) :
    Silent (.app (retainCallback PL L m f j p) z)
      (rawExtractAt PL L m j (rawWApplyAt PL L (.app (.app f (p.plug z)) j) m)) := by
  unfold retainCallback
  have e:=silentBeta PL (rawExtractAt PL L (m.ren (·+1)) (j.ren (·+1))
    (rawWApplyAt PL L (.app (.app (f.ren (·+1)) p) (j.ren (·+1))) (m.ren (·+1)))) hz
  unfold Term.plug at e ⊢
  simp only [rawExtractSub,rawWApplySub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem diagonalCallbackApply (m b f j k : Term) (hk : Value k) :
    Silent (.app (diagonalCallback PL L m b f j) k)
      (rawExtractAt PL L m j (rawWApplyAt PL L (.app (.app f (diagonalIter k f b (rawWAbstract rawOneBody))) j) m)) := by
  unfold diagonalCallback
  have e:=silentBeta CN (rawExtractAt PL L (m.ren (·+1)) (j.ren (·+1))
    (rawWApplyAt PL L (.app (.app (f.ren (·+1))
      (diagonalIter (.var 0) (f.ren (·+1)) (b.ren (·+1)) (rawWAbstract rawOneBody))) (j.ren (·+1))) (m.ren (·+1)))) hk
  unfold Term.plug at e
  simp only [rawExtractSub,rawWApplySub,diagonalIterSub,rawOneWSub,Term.sub,termSubRen,termSubId] at e
  exact e

#print axioms rawHighApply
#print axioms highAtWApply
#print axioms retainCallbackApply
#print axioms diagonalCallbackApply
end NativeLongAsk.IterativeCollapseTerms
