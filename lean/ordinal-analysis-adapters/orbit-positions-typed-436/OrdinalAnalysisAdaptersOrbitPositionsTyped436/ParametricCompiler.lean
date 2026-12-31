import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricPR
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericTerms
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.ParametricPR.Typed
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics (rawSucc rawPair pairFstTerm pairSndTerm)
open NativeQuery.NativeChurchBuilders (PairType)

def VTy : Ty := .arr CN CN
def CTy : Ty := .arr CN (.arr CN CN)

/-- Actual pure typed compiler of parameterized PR syntax. Each occurrence
of an input oracle is a lambda application to the supplied typed term,
and primitive recursion uses Church iteration at the finite pair type. -/
def compile {g : Nat} {Δ : List Kind} {Γ : List Ty} {n : Nat}
    (p : Expr n) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy)
    (xs : Fin n → Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  match p with
  | .zero=>cn 0
  | .succ=>cnSucc (xs 0)
  | .proj i=>xs i
  | .mask=>v.app (xs 0)
  | .cmp=>(c.app (xs 0)).app (xs 1)
  | .comp f args=>compile f v c (fun i=>compile (args i) v c xs)
  | .recN b h=>
    let P := numPairTy
    let hP := numPairG g Δ
    let pvar : Tm g Δ (P::Γ) P:=Tm.var 0 rfl hP
    let ix:=numFst pvar
    let acc:=numSnd pvar
    let step:=Tm.lam hP (numPair (cnSucc ix)
      (compile h (v.weak P) (c.weak P) (Fin.cases acc (Fin.cases ix (fun i=>(xs i.succ).weak P)))))
    let init:=numPair (cn 0) (compile b v c (fun i=>xs i.succ))
    numSnd (cnIter (xs 0) hP step init)
termination_by structural p

/-- Raw term equations are kept independent of the typing certificates. -/
def rawCompile {n : Nat} (p : Expr n) (v c : Term) (xs : Fin n→Term) : Term :=
  match p with
  | .zero => NativeLongAsk.numeral 0
  | .succ => rawSucc (xs 0)
  | .proj i => xs i
  | .mask=>.app v (xs 0)
  | .cmp=>.app (.app c (xs 0)) (xs 1)
  | .comp f args=>rawCompile f v c (fun i=>rawCompile (args i) v c xs)
  | .recN b h=>
    let P := PairType CN CN
    let ix := pairFstTerm CN CN (.var 0)
    let acc := pairSndTerm CN CN (.var 0)
    let step := Term.lam P (rawPair CN CN (rawSucc ix)
      (rawCompile h (v.ren (·+1)) (c.ren (·+1))
        (Fin.cases acc (Fin.cases ix (fun i=>(xs i.succ).ren (·+1))))))
    let init := rawPair CN CN (NativeLongAsk.numeral 0) (rawCompile b v c (fun i=>xs i.succ))
    pairSndTerm CN CN (.app (.app (.spec (xs 0) P) step) init)
termination_by structural p

private theorem casesTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty} {n : Nat}
    (x : Tm g Δ Γ A) (f : Fin n → Tm g Δ Γ A) (i : Fin (n+1)) :
    (Fin.cases (motive:=fun _=>Tm g Δ Γ A) x f i).term = Fin.cases (motive:=fun _=>Term) x.term (fun j=>(f j).term) i := by
  exact Fin.cases rfl (fun _=>rfl) i

theorem compileTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} {n : Nat}
    (p : Expr n) (v : Tm g Δ Γ VTy) (c : Tm g Δ Γ CTy) (xs : Fin n→Tm g Δ Γ CN) :
    (compile p v c xs).term=rawCompile p v.term c.term (fun i=>(xs i).term) := by
  induction p generalizing Γ with
  | zero=>exact cnTerm _
  | succ=>exact cnSuccTerm _
  | proj=>rfl
  | mask=>rfl
  | cmp=>rfl
  | comp f args ih ihg=>simp only [compile,rawCompile,ih,ihg]
  | recN b h ihb ihh=>
    simp only [compile,rawCompile,numSndTerm,cnIterTerm,numPairTerm,cnTerm,cnSuccTerm,
      Tm.lam,Tm.var,numFstTerm,ihb,ihh,casesTerm,Tm.weak,Tm.rename]
    rfl

#print axioms compile
#print axioms compileTerm
end NativeLongAsk.ParametricPR.Typed
