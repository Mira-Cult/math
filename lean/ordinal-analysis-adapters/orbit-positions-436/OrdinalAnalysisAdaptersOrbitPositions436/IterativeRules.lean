import OrdinalAnalysisAdaptersOrbitPositions436.PositionCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

/-- The supplied index's actual zero/successor/limit structure. At a limit
the function names a strictly lower tag, with cofinality supplied separately. -/
inductive TagCase where
 | zero
 | succ (previous : Nat)
 | limit (sequence : Nat→Nat)

structure CoherentTags (I:Index) where
 kind : Nat→TagCase
 bottomValid : I.valid I.bottom=true
 bottomZero : kind I.bottom=.zero
 zeroExact : ∀ i,I.valid i=true→kind i=.zero→i=I.bottom
 min : ∀ i,I.valid i=true→i=I.bottom∨I.before I.bottom i=true
 succValid : ∀ i j,I.valid i=true→kind i=.succ j→I.valid j=true∧I.before j i=true
 limitValid : ∀ i f,I.valid i=true→kind i=.limit f→∀ n,I.valid (f n)=true∧I.before (f n) i=true
 limitCover : ∀ i f,I.valid i=true→kind i=.limit f→∀ j,I.valid j=true→
   I.before j i=true→∃ n,I.before j (f n)=true

def principal (i:Nat)(a:RawTerm):RawTerm:=.cons i a .zero
def unit (I:Index):RawTerm:=principal I.bottom .zero

inductive Domain where
 | empty | successor | numeric | high (μ:Nat)
 deriving DecidableEq

def Domain.collapse (I:Index)(i:Nat):Domain→Domain
 | .empty=>.empty
 | .successor | .numeric=>.numeric
 | .high μ=>if I.before μ i then .high μ else .numeric

/-- Literal domain rule, independent of an evaluator or proof predicate. -/
def domain {I:Index}(C:CoherentTags I):RawTerm→Domain
 | .zero=>.empty
 | .cons _ _ (.cons j a t)=>domain C (.cons j a t)
 | .cons i .zero .zero=>
   match C.kind i with
   | .zero=>.successor
   | .succ μ=>.high μ
   | .limit _=>.numeric
 | .cons i (.cons j a t) .zero=>(domain C (.cons j a t)).collapse I i

inductive BranchInput where
 | num (n:Nat)
 | high (r:RawTerm)
def BranchInput.numValue : BranchInput→Nat
 | .num n=>n
 | .high _=>0
def BranchInput.highValue : BranchInput→RawTerm
 | .num _=>.zero
 | .high r=>r

def repeatRaw (i:Nat)(a:RawTerm):Nat→RawTerm
 | 0=>.zero
 | n+1=>.cons i a (repeatRaw i a n)

/-- Equation (4.4), including the nonconstant high iteration (4.5)
with seed exactly one, rather than the finite-ID convention. -/
def branch {I:Index}(C:CoherentTags I):RawTerm→BranchInput→RawTerm
 | .zero,_=>.zero
 | .cons i a (.cons j b t),z=>.cons i a (branch C (.cons j b t) z)
 | .cons i .zero .zero,z=>
   match C.kind i with
   | .zero=>.zero
   | .succ _=>z.highValue
   | .limit f=>principal (f z.numValue) .zero
 | .cons i (.cons j b t) .zero,z=>
   let a:=ParameterFreeReaders.Buchholz.Term.cons j b t
   match domain C a with
   | .empty=>.zero
   | .successor=>repeatRaw i (branch C a (.num 0)) (z.numValue+1)
   | .numeric=>principal i (branch C a z)
   | .high μ=>
     if I.before μ i then principal i (branch C a z)
     else
       let x:=Nat.rec (unit I) (fun _ x=>principal μ (branch C a (.high x))) z.numValue
       principal i (branch C a (.high x))
termination_by t _=>sizeOf t
decreasing_by all_goals simp; omega

theorem highIterative {I:Index}(C:CoherentTags I){i μ:Nat}{a:RawTerm}
    (h:a≠.zero)(hd:domain C a=.high μ)(hn:I.before μ i=false)(n:Nat):
    branch C (principal i a) (.num n)=
      principal i (branch C a (.high (Nat.rec (unit I)
        (fun _ x=>principal μ (branch C a (.high x))) n))) :=by
  cases a with
  | zero=>contradiction
  | cons j b t=>simp [principal,branch,hd,hn,BranchInput.numValue]

theorem highRetained {I:Index}(C:CoherentTags I){i μ:Nat}{a:RawTerm}
    (h:a≠.zero)(hd:domain C a=.high μ)(hn:I.before μ i=true)(z:RawTerm):
    branch C (principal i a) (.high z)=principal i (branch C a (.high z)):=by
  cases a with
  | zero=>contradiction
  | cons j b t=>simp [principal,branch,hd,hn]

#print axioms highIterative
#print axioms highRetained
end NativeLongAsk.OrderSemantic.OrbitPosition
