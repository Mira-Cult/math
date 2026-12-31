import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCompiler
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
open NativeQuery.NativeChurchBuilders (PairType)
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.FinitePlan
open NativeLongAsk NativeLazyReceipt
open Aperture.Bridge

/-- Exact beta substitution under the numeric recursion compiler, including
both supplied oracle terms. -/
theorem rawCompileSub {n : Nat} (p : Expr n) (v c : Term) (xs : Fin n→Term) (f : Nat→Term) :
    (rawCompile p v c xs).sub f = rawCompile p (v.sub f) (c.sub f) (fun i=>(xs i).sub f) := by
  induction p generalizing v c f with
  | zero=>exact canonicalNumeralSub 0 f
  | succ=>exact rawSuccSub _ _
  | proj=>rfl
  | mask=>rfl
  | cmp=>rfl
  | comp p args ih ihg=>simp only [rawCompile,ih,ihg]
  | recN b h ihb ihh=>
    simp only [rawCompile,pairSndSub,Term.sub,rawPairSub,rawSuccSub,pairFstSub,
      pairSndSub,Term.upSub,ihb,canonicalNumeralSub]
    congr 1
    congr 1
    congr 1
    congr 1
    apply congrArg (rawPair CN CN (rawSucc (pairFstTerm CN CN (.var 0))))
    rw [ihh,termSubLift,termSubLift]
    apply congrArg (rawCompile h ((v.sub f).ren (·+1)) ((c.sub f).ren (·+1)))
    funext i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · rfl
    · refine Fin.cases ?_ (fun k=>?_ ) j
      · rfl
      · exact termSubLift _ _

def rawParamStep {n : Nat} (h : Expr (n+2)) (v c : Term) (xs : Fin (n+1)→Term) : Term :=
  let ix := pairFstTerm CN CN (.var 0)
  let acc := pairSndTerm CN CN (.var 0)
  .lam (PairType CN CN) (rawPair CN CN (rawSucc ix)
    (rawCompile h (v.ren (·+1)) (c.ren (·+1))
      (Fin.cases acc (Fin.cases ix (fun i=>(xs i.succ).ren (·+1))))))

theorem rawParamStepApply {n : Nat} (h : Expr (n+2)) (v c : Term) (xs : Fin (n+1)→Term)
    {p : Term} (vp : Value p) : Silent (.app (rawParamStep h v c xs) p)
      (rawPair CN CN (rawSucc (pairFstTerm CN CN p))
        (rawCompile h v c (Fin.cases (pairSndTerm CN CN p)
          (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ))))) := by
  let body := rawPair CN CN (rawSucc (pairFstTerm CN CN (.var 0)))
    (rawCompile h (v.ren (·+1)) (c.ren (·+1))
      (Fin.cases (pairSndTerm CN CN (.var 0))
        (Fin.cases (pairFstTerm CN CN (.var 0)) (fun i=>(xs i.succ).ren (·+1)))))
  have e := silentBeta (PairType CN CN) body vp
  have eq : body.plug p =
      rawPair CN CN (rawSucc (pairFstTerm CN CN p))
        (rawCompile h v c (Fin.cases (pairSndTerm CN CN p)
          (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ)))) := by
    unfold body Term.plug
    rw [rawPairSub,rawSuccSub,pairFstSub,rawCompileSub]
    change rawPair CN CN (rawSucc (pairFstTerm CN CN p))
      (rawCompile h ((v.ren (·+1)).plug p) ((c.ren (·+1)).plug p) _) = _
    rw [plugLift,plugLift]
    apply congrArg (rawPair CN CN (rawSucc (pairFstTerm CN CN p)))
    apply congrArg (rawCompile h v c)
    funext i
    refine Fin.cases ?_ (fun j=>?_ ) i
    · exact pairSndSub CN CN (.var 0) _
    · refine Fin.cases ?_ (fun k=>?_ ) j
      · exact pairFstSub CN CN (.var 0) _
      · exact plugLift _ _
  rw [eq] at e
  exact e

/-- Observational numerical function semantics for each of the two
supplied pure tag functions. The compiler preserves them for every
numeral-representing input, not just for canonical syntax. -/
def MaskRep (f : Nat→Nat) (v : Term) : Prop :=
  ∀ n t, NumRep n t → NumRep (f n) (.app v t)
def CmpRep (f : Nat→Nat→Nat) (c : Term) : Prop :=
  ∀ a b t u, NumRep a t → NumRep b u → NumRep (f a b) (.app (.app c t) u)

theorem rawCompileRep {n : Nat} (p : Expr n) (v c : Term) (mv : Nat→Nat)
    (mc : Nat→Nat→Nat) (vr : MaskRep mv v) (cr : CmpRep mc c)
    (xs : Fin n→Term) (ν : Fin n→Nat)
    (h : ∀ i, NumRep (ν i) (xs i)) : NumRep (eval p mv mc ν) (rawCompile p v c xs) := by
  induction p with
  | zero=>exact canonicalNumRep 0
  | succ=>exact rawSuccRep (xs 0) (h 0)
  | proj i=>exact h i
  | mask=>exact vr _ _ (h 0)
  | cmp=>exact cr _ _ _ _ (h 0) (h 1)
  | comp p args ih ihg=>
    exact ih (fun i=>rawCompile (args i) v c xs) (fun i=>eval (args i) mv mc ν)
      (fun i=>ihg i xs ν h)
  | @recN n b hpr ihb ihh=>
    let init := rawPair CN CN (NativeLongAsk.numeral 0) (rawCompile b v c (fun i=>xs i.succ))
    let step := rawParamStep hpr v c xs
    let vals := fun j => eval (Expr.recN b hpr) mv mc (Fin.cases j (fun i=>ν i.succ))
    have vinit : Value init := .gen _ _
    have vstep : Value step := .lam _ _
    have hinit : PairNumValue 0 (vals 0) init :=
      pairValueOfValue vinit (rawPairNumRep (canonicalNumRep 0) (ihb _ _ (fun i=>h i.succ)))
    have run : ∀ j, ∃ p : Term, ValueIteration step j init p ∧ PairNumValue j (vals j) p := by
      intro j
      induction j with
      | zero=>exact ⟨init,.zero _ vinit,hinit⟩
      | succ j ih=>
        obtain ⟨p,iter,rep⟩ := ih
        have first := rep.2.1
        have second := rep.2.2
        let ins : Fin (n+2)→Term := Fin.cases (pairSndTerm CN CN p) (Fin.cases (pairFstTerm CN CN p) (fun i=>xs i.succ))
        let nums : Fin (n+2)→Nat := Fin.cases (vals j) (Fin.cases j (fun i=>ν i.succ))
        have hargs : ∀ i, NumRep (nums i) (ins i) := by
          intro i
          refine Fin.cases second (fun r=>?_ ) i
          refine Fin.cases first (fun k=>h k.succ) r
        have hrec := ihh ins nums hargs
        have rep' := rawPairNumRep (rawSuccRep _ first) hrec
        obtain ⟨q,hq,rq⟩ := rep'
        have hs := silentTrans (rawParamStepApply hpr v c xs rep.1) hq
        exact ⟨q,.succ iter hs rq.1,rq⟩
    obtain ⟨p,iter,rep⟩ := run (ν 0)
    have hs := numEliminate (h 0) (PairType CN CN) vstep vinit iter
    have eq : vals (ν 0)=eval (Expr.recN b hpr) mv mc ν := by
      unfold vals
      congr 1
      funext i
      exact Fin.cases rfl (fun j=>rfl) i
    rw [←eq]
    change NumRep (vals (ν 0)) (pairSndTerm CN CN (.app (.app (.spec (xs 0) (PairType CN CN)) step) init))
    exact rawSndNumRep (m:=ν 0) ⟨p,hs,rep⟩

theorem compileRep {g : Nat} {Δ : List Kind} {Γ : List Ty} {n : Nat}
    (p : Expr n) (v : IterativeCollapseTerms.Tm g Δ Γ VTy)
    (c : IterativeCollapseTerms.Tm g Δ Γ CTy) (mv : Nat→Nat) (mc : Nat→Nat→Nat)
    (vr : MaskRep mv v.term) (cr : CmpRep mc c.term)
    (xs : Fin n→IterativeCollapseTerms.Tm g Δ Γ CN) (ν : Fin n→Nat)
    (h : ∀ i, NumRep (ν i) (xs i).term) : NumRep (eval p mv mc ν) (compile p v c xs).term := by
  rw [compileTerm]
  exact rawCompileRep p _ _ mv mc vr cr _ ν h

#print axioms rawCompileSub
#print axioms rawParamStepApply
#print axioms rawCompileRep
#print axioms compileRep
end NativeLongAsk.ParametricPR.Typed
