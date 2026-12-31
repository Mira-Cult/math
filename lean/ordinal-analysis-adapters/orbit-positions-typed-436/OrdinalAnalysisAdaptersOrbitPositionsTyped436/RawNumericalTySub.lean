import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighTySub
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCompilerSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics
open NativeQuery.NativeChurchBuilders (PairType)
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt

theorem pairTypeTySub (A B : Ty) (s : Nat→Ty) : (PairType A B).sub s=PairType (A.sub s) (B.sub s) := by
  unfold PairType
  have h (a : Ty) : (a.ren (·+1)).sub (Ty.upSub s)=(a.sub s).ren (·+1) := by rw [Ty.sub_ren,Ty.ren_sub];rfl
  simp only [Ty.sub,h,Ty.upSub]
  rfl

theorem rawPairTySub (A B : Ty) (x y : Term) (s : Nat→Ty) :
    (rawPair A B x y).tySub s=rawPair (A.sub s) (B.sub s) (x.tySub s) (y.tySub s) := by
  unfold rawPair
  have h (a : Ty) : (a.ren (·+1)).sub (Ty.upSub s)=(a.sub s).ren (·+1) := by rw [Ty.sub_ren,Ty.ren_sub];rfl
  simp only [Term.tySub,Ty.sub,h,termTySubTermRen,termTySubLift,Ty.upSub]

theorem pairFstTySub (A B : Ty) (x : Term) (s : Nat→Ty) : (pairFstTerm A B x).tySub s=pairFstTerm (A.sub s) (B.sub s) (x.tySub s) := rfl
theorem pairSndTySub (A B : Ty) (x : Term) (s : Nat→Ty) : (pairSndTerm A B x).tySub s=pairSndTerm (A.sub s) (B.sub s) (x.tySub s) := rfl

theorem rawCompileTySub {n : Nat} (p : Expr n) (v c : Term) (xs : Fin n→Term) (s : Nat→Ty) :
    (rawCompile p v c xs).tySub s=rawCompile p (v.tySub s) (c.tySub s) (fun i=>(xs i).tySub s) := by
  induction p generalizing v c s with
  | zero=>rfl
  | succ=>exact rawSuccTySub _ _
  | proj=>rfl
  | mask=>rfl
  | cmp=>rfl
  | comp p a hp ha=>simp only [rawCompile,hp,ha]
  | recN b h hb hh=>
    simp only [rawCompile,Term.tySub,rawPairTySub,pairSndTySub,pairFstTySub,rawSuccTySub,closedCNSub,pairTypeTySub,
      termTySubTermRen,hb,hh]
    congr 1
    congr 1
    congr 1
    congr 1
    apply congrArg (rawPair CN CN (rawSucc (pairFstTerm CN CN (.var 0))))
    apply congrArg (rawCompile h ((v.tySub s).ren (·+1)) ((c.tySub s).ren (·+1)))
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · refine Fin.cases ?_ (fun k=>?_) j
      · rfl
      · exact termTySubTermRen _ _ _

theorem rawEqZeroTySub (x y : Term) (s : Nat→Ty) : (rawEqZero x y).tySub s=rawEqZero (x.tySub s) (y.tySub s) := by
  unfold rawEqZero
  rw [rawCompileTySub]
  simp only [Term.tySub,closedCNSub]
  congr 1
  funext i
  exact Fin.cases rfl (fun _=>rfl) i

#print axioms rawCompileTySub
#print axioms rawEqZeroTySub
end NativeLongAsk.IterativeCollapseTerms
