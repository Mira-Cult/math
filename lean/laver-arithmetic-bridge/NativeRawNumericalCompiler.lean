import NativeRawCompilerRecipe
import NativePrimitiveRecursion
import NativeChronologicalOracle


/-! Literal erasure of the numerical PR-to-Church compiler. The
arguments are raw terms, not dependent typed proof objects. -/
namespace NativeQuery.NativeRawPRCompiler
open Aperture.Bridge
open NativeLongAsk (Term Ty CN)
open NativeQuery.NativeRawChurchBuilders NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.NativePrimitiveRecursion

def index : Term := fstRaw CN CN (v 0)
def accumulator : Term := sndRaw CN CN (v 0)
def stepArguments (xs : Fin (n+1)→Term) : Fin (n+2)→Term :=
  Fin.cases accumulator (Fin.cases index (fun i=>weaken (xs i.succ)))

def recResult (count base stepBody : Term) : Term :=
  let P := PairType CN CN
  let step := .lam P (mkPairRaw CN CN (succRaw index) stepBody)
  let init := mkPairRaw CN CN (NativeLongAsk.numeral 0) base
  sndRaw CN CN (iterRaw P count step init)

def compileRaw {n : Nat} (p : PR n) (xs : Fin n→Term) : Term :=
  match p with
  | .zero=>NativeLongAsk.numeral 0
  | .succ=>succRaw (xs 0)
  | .proj i=>xs i
  | .comp f gs=>compileRaw f (fun i=>compileRaw (gs i) xs)
  | .recN b h=>recResult (xs 0) (compileRaw b (fun i=>xs i.succ)) (compileRaw h (stepArguments xs))
termination_by structural p

theorem compileRawExact {g : Nat} {κ : List Nat} {Γ : List Ty} {n : Nat}
    (p : PR n) (xs : Fin n→Tm g κ Γ CN) :
    (compilePR p xs).term=compileRaw p (fun i=>(xs i).term) := by
  induction p generalizing Γ with
  | zero=> exact numeralErases _
  | succ=> exact succErases _
  | proj i=>rfl
  | comp f gs hf hg=>
    simp only [compilePR,compileRaw,hf,hg]
  | recN b h hb hh=>
    simp only [compilePR,compileRaw,recResult,sndErases,iterErases,Tm.lam,pairErases,succErases,fstErases,
      numeralErases,hb,hh,Tm.var]
    congr 1
    congr 1
    apply congrArg (fun x=>Term.lam (PairType CN CN) (mkPairRaw CN CN (succRaw index) x))
    apply congrArg (compileRaw h)
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_ ) j) i
    · simp [stepArguments,accumulator,sndErases,v]
    · change (fst _ _ _).term=fstRaw CN CN (v 0)
      rw [fstErases]
      rfl
    · rfl

#print axioms compileRawExact
end NativeQuery.NativeRawPRCompiler


/-! Exact proof-free raw term assembly for chronological query/cache
implementation and final launch. -/
namespace NativeQuery.NativeRawChronological
open Aperture.Bridge
open NativeLongAsk (Term Ty CN)
open NativeQuery.NativeRawChurchBuilders NativeQuery.NativeRawPRCompiler
open NativeQuery.NativeChronologicalOracle NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders
open NativeQuery.AddressedTypeTranslation
set_option maxHeartbeats 25000
set_option maxRecDepth 3000
attribute [local irreducible] prefixAppend prefixLookup NativeQuery.NativeChronologicalOracle.failure missing failedIndex compileRaw NativeQuery.NativePrimitiveRecursion.compilePR
set_option allowUnsafeReducibility true
attribute [local reducible] NativeQuery.NativeTypedBuilders.C NativeQuery.AddressedTypeTranslation.M

def unaryRaw (p : PR 1) (x : Term) : Term := compileRaw p (Fin.cases x Fin.elim0)
def binaryRaw (p : PR 2) (x y : Term) : Term := compileRaw p (Fin.cases x (Fin.cases y Fin.elim0))
def ifZeroRaw (x y z : Term) : Term :=
  let Th := Ty.arr CN CN
  let onZero := Term.lam CN (weaken y)
  let onSucc := Term.lam CN (weaken z)
  let step := Term.lam Th (weaken onSucc)
  .app (iterRaw Th x step onZero) (NativeLongAsk.numeral 0)

def oneStepRaw (p : PR 2) : Term :=
  let Y := v 0; let k := v 1; let s := v 2
  let test := binaryRaw (failure p) Y s
  let success := Term.app (.app k (NativeLongAsk.numeral 0)) (binaryRaw prefixAppend Y s)
  let bad := unaryRaw failedIndex s
  .lam CN (.lam (C CN) (.ask (.lam CN (ifZeroRaw test success bad))))

def fillRaw (p : PR 2) (l : Term) : Term :=
  let s := v 1; let k := v 0
  let count := binaryRaw missing (weaken (weaken l)) s
  let A := M CN
  let step := Term.lam A (bindRaw CN CN (v 0) (.lam CN (oneStepRaw p)))
  let m := iterRaw A count step (etaRaw CN (NativeLongAsk.numeral 0))
  .lam CN (.lam (C CN) (.app (.app m s) k))

def oracleRaw (p : PR 2) : Term :=
  let k := v 0; let s := v 1; let i := v 3
  let read := Term.lam CN (.lam CN (.lam (C CN) (.app (.app k (binaryRaw prefixLookup i s)) s)))
  .lam CN (bindRaw CN CN (fillRaw p (succRaw (v 0))) read)

def finalKRaw (p : PR 2) : Term :=
  let s := v 0; let m := v 1
  let nextK := Term.lam CN (.lam CN (v 3))
  .lam CN (.lam CN (.app (.app (fillRaw p (succRaw (succRaw m))) s) nextK))

def launchRaw (p : PR 2) (t : Term) : Term :=
  let m := Term.app (.lam (.arr CN (M CN)) t) (oracleRaw p)
  .app (.app m (NativeLongAsk.numeral 0)) (finalKRaw p)

variable {g : Nat} {κ : List Nat} {Γ : List Ty}

theorem unaryExact (p : PR 1) (x : Tm g κ Γ CN) : (unaryN p x).term=unaryRaw p x.term := by
  rw [unaryN,compileRawExact,unaryRaw]
  apply congrArg (compileRaw p)
  funext i
  exact Fin.cases rfl (fun j=>j.elim0) i

theorem binaryExact (p : PR 2) (x y : Tm g κ Γ CN) : (binaryN p x y).term=binaryRaw p x.term y.term := by
  rw [binaryN,compileRawExact,binaryRaw]
  apply congrArg (compileRaw p)
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>k.elim0) j) i

theorem ifZeroExact (x y z : Tm g κ Γ CN) : (ifZero x y z).term=ifZeroRaw x.term y.term z.term := by
  simp only [ifZero,ifZeroRaw,Tm.app,iterErases,Tm.lam,Tm.weak,Tm.rename,numeralErases,weaken]

theorem oneStepExact (p : PR 2) : (oneStep (g:=g) (κ:=κ) (Γ:=Γ) p).term=oneStepRaw p := by
  simp only [oneStep,oneStepRaw,Tm.lam,Tm.ask]
  rw [ifZeroExact]
  simp only [binaryExact,unaryExact,Tm.app,numeralErases,Tm.var,C,v]

theorem fillExact (p : PR 2) (l : Tm g κ Γ CN) : (fill p l).term=fillRaw p l.term := by
  simp only [fill,fillRaw,Tm.lam,Tm.app,Tm.weak,Tm.rename,iterErases,bindErases,etaErases,
    oneStepExact,binaryExact,numeralErases,Tm.var,weaken]
  rfl

theorem oracleExact (p : PR 2) : (oracle (g:=g) (κ:=κ) (Γ:=Γ) p).term=oracleRaw p := by
  simp only [oracle,oracleRaw,Tm.lam]
  rw [bindErases,fillExact,succErases]
  simp only [Tm.app,binaryExact,Tm.var,C,v]

theorem finalKExact (p : PR 2) : (finalK (g:=g) (κ:=κ) (Γ:=Γ) p).term=finalKRaw p := by
  simp only [finalK,finalKRaw,Tm.lam,Tm.app,fillExact,succErases,Tm.var]
  rfl

theorem launchExact (p : PR 2) (t : Tm g [] [.arr CN (M CN)] (M CN)) :
    (launch p t).term=launchRaw p t.term := by
  simp only [launch,launchRaw,Tm.app,Tm.lam,oracleExact,finalKExact,numeralErases]

#print axioms launchExact
#print axioms oracleExact
#print axioms fillExact
#print axioms oneStepExact
end NativeQuery.NativeRawChronological

