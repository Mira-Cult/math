import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericParameter
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinCollapseNumericRows
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four table2PR tableLookup)

/-- A parameter is the next code n and the packed previous row.
The row stores one bit per pair key below pair(n,n). -/
def lookupPR : PR 3 :=
  let p : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let b : PR 3 := .proj 2
  let n := one first p
  let w := one second p
  ltIf a n (ltIf b n (tableLookup (pair n n) (pair a b) w) .zero) .zero

def rowBody (rule : PR 3) : PR 4 :=
  let key : PR 4 := .proj 0
  let n : PR 4 := .proj 2
  let prior : PR 4 := .proj 3
  three rule (pair n prior) (one first key) (one second key)

def nextRow (rule : PR 3) : PR 2 :=
  let n : PR 2 := .proj 0
  let prior : PR 2 := .proj 1
  let k := inc n
  three (table2PR (rowBody rule)) (pair k k) n prior

def statePR (rule : PR 3) : PR 1 :=
  .recN .zero (two (nextRow rule) (.proj 1) (.proj 0))

def parameterPR (rule : PR 3) : PR 1 :=
  pair (.proj 0) (one (statePR rule) (.proj 0))

namespace Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def lookup (p a b : M) := at3 lookupPR p a b
def state (rule : PR 3) (n : M) := at1 (statePR rule) n
def param (rule : PR 3) (n : M) := at1 (parameterPR rule) n

theorem lookupExact (n row a b : M) :
    lookup (pairN n row) a b=
      if a<ₚn then if b<ₚn then slot (P (pairN n n)⊖ₚpairN a b) row else Z else Z := by
  unfold lookup lookupPR at3
  simp only [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM,tableLookupM,pairE,oneE,fE,gE,
    Equations.zero,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,fstPair,sndPair]

theorem stateZero (rule : PR 3) : state rule (Z:M)=Z := by
  unfold state statePR at1
  rw [Equations.recZ,Equations.zero]

theorem stateSucc (rule : PR 3) (n : M) :
    state rule (S n)=table2M (rowBody rule) (pairN (S n) (S n)) n (state rule n) := by
  unfold state statePR at1
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  unfold nextRow at2 table2M
  rw [threeE,pairE,incE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]

theorem paramExact (rule : PR 3) (n : M) : param rule n=pairN n (state rule n) := by
  unfold param parameterPR at1 state
  simp only [pairE,oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero]

theorem rowBodyEval (rule : PR 3) (key row n prior : M) :
    at4 (rowBody rule) key row n prior=at3 rule (pairN n prior) (Packed.F key) (Packed.G key) := by
  unfold rowBody at4
  rw [threeE,pairE]
  simp only [oneE,fE,gE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]

theorem lookupZero (rule : PR 3) (a b : M) :
    lookup (param rule Z) a b=Z := by
  rw [paramExact,lookupExact]
  have no:¬a<ₚZ:=fun h=>noSuccZ _ h
  rw [ite_eq_right no]

theorem lookupSucc (rule : PR 3) (n a b : M) (ha : a<ₚS n) (hb : b<ₚS n) :
    lookup (param rule (S n)) a b=at3 rule (param rule n) a b := by
  rw [paramExact,paramExact,lookupExact,ite_eq_left ha,ite_eq_left hb,stateSucc]
  rw [table2Entry _ _ _ _ _ (pairStrict ha hb)]
  unfold course2M
  rw [rowBodyEval,fstPair,sndPair]

#print axioms lookupSucc
end Model
end FiniteOrderAnalysis.HenkinCollapseNumericRows

