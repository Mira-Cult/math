import PRAL2BridgeMathlib436.QuantifierFreeSchemaTruth

/-! Reusable literal arithmetic axiom-schema interpreter. The only
individual schema evidence is its exact row code and arithmetic law
in every PRA model. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
attribute [local instance] Classical.propDecidable
variable {T : L2.Form→Prop} {Γ : List L2.Form}

inductive TermTemplate (m : Nat) where
  | arg (i : Fin m)
  | zero
  | succ (p : TermTemplate m)
  | add (p q : TermTemplate m)
  | mul (p q : TermTemplate m)
namespace TermTemplate
variable {m k : Nat}
def code (gs : Fin m→PR k) : TermTemplate m→PR k
  | .arg i=>gs i
  | .zero=>code1 1 .zero
  | .succ p=>code1 2 (p.code gs)
  | .add p q=>code2 3 (p.code gs) (q.code gs)
  | .mul p q=>code2 4 (p.code gs) (q.code gs)

def codeM {M : Type} [Ops M] [Model M] (xs : Fin m→M) : TermTemplate m→M
  | .arg i=>xs i
  | .zero=>codeOneM 1 Z
  | .succ p=>codeOneM 2 (p.codeM xs)
  | .add p q=>codeTwoM 3 (p.codeM xs) (q.codeM xs)
  | .mul p q=>codeTwoM 4 (p.codeM xs) (q.codeM xs)

def meaning {M : Type} [Ops M] [Model M] (xs : Fin m→M) : TermTemplate m→M
  | .arg i=>xs i
  | .zero=>Z
  | .succ p=>S (p.meaning xs)
  | .add p q=>p.meaning xs ⊕ₚ q.meaning xs
  | .mul p q=>at2 timesPR (p.meaning xs) (q.meaning xs)

theorem codeModel {M : Type} [Ops M] [Model M] (p : TermTemplate m) (gs : Fin m→PR k) (xs : Fin k→M) :
    eval (p.code gs) xs=p.codeM (fun i=>eval (gs i) xs) := by
  induction p with
  | arg i=>rfl
  | zero=>simp only [code,code1Model,codeM,Equations.zero]
  | succ p ih=>simp only [code,code1Model,codeM,ih]
  | add p q ih jh=>simp only [code,code2Model,codeM,ih,jh]
  | mul p q ih jh=>simp only [code,code2Model,codeM,ih,jh]

theorem meaningModel {M : Type} [Ops M] [Model M] (p : TermTemplate m) (xs : Fin m→M) (a : M) :
    termEvalM a (p.codeM xs)=p.meaning (fun i=>termEvalM a (xs i)) := by
  induction p with
  | arg i=>rfl
  | zero=>exact termEvalZero a
  | succ p ih=>rw [codeM,termEvalSucc,meaning,ih]
  | add p q ih jh=>rw [codeM,termEvalAdd,meaning,ih,jh]
  | mul p q ih jh=>rw [codeM,termEvalMul,meaning,ih,jh]

theorem validCode (p : TermTemplate m) (gs : Fin m→PR k) (ts : Fin k→Term)
    (valid : ∀ i,D T Γ ((termValid (gs i)).compile ts)) :
    D T Γ ((termValid (p.code gs)).compile ts) := by
  induction p with
  | arg i=>exact valid i
  | zero=>
    apply (graphFromModelEquality (termValidProgram (code1 1 (.zero : PR k))) (constant 1) ?_ ts (.num 1)).mpr
    · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
    · intro M _ _ xs
      rw [constE]
      apply (termValidModel _ xs).mpr
      rw [code1Model,Equations.zero]
      exact termZeroValid
  | succ p ih =>
    change D T Γ (graph (termValidProgram (code1 2 (p.code gs))) ts (.num 1))
    apply graphFromModelPredicateImp (termValidProgram (p.code gs)) _ ?_ ts ih
    intro M _ _ xs h
    apply (termValidModel _ xs).mpr
    rw [code1Model,termSuccValid]
    exact (termValidModel _ xs).mp h
  | add p q ih jh =>
    change D T Γ (graph (termValidProgram (code2 3 (p.code gs) (q.code gs))) ts (.num 1))
    apply graphFromModelPredicateImp2 (termValidProgram (p.code gs)) (termValidProgram (q.code gs)) _ ?_ ts ih jh
    intro M _ _ xs h j
    apply (termValidModel _ xs).mpr
    rw [code2Model,termBinaryValid _ (Or.inl rfl)]
    exact ⟨(termValidModel _ xs).mp h,(termValidModel _ xs).mp j⟩
  | mul p q ih jh =>
    change D T Γ (graph (termValidProgram (code2 4 (p.code gs) (q.code gs))) ts (.num 1))
    apply graphFromModelPredicateImp2 (termValidProgram (p.code gs)) (termValidProgram (q.code gs)) _ ?_ ts ih jh
    intro M _ _ xs h j
    apply (termValidModel _ xs).mpr
    rw [code2Model,termBinaryValid _ (Or.inr rfl)]
    exact ⟨(termValidModel _ xs).mp h,(termValidModel _ xs).mp j⟩
end TermTemplate

inductive ArithTemplate (m : Nat) where
  | eq (p q : TermTemplate m)
  | lt (p q : TermTemplate m)
  | imp (p q : ArithTemplate m)
  | neg (p : ArithTemplate m)
namespace ArithTemplate
variable {m k : Nat}
def compile (gs : Fin m→PR k) : ArithTemplate m→QFCode k
  | .eq p q=>.eq (p.code gs) (q.code gs)
  | .lt p q=>.lt (p.code gs) (q.code gs)
  | .imp p q=>.imp (p.compile gs) (q.compile gs)
  | .neg p=>.neg (p.compile gs)
def or (p q : ArithTemplate m) := imp (neg p) q
def iffCode (p q : ArithTemplate m) := neg (imp (imp p q) (neg (imp q p)))

def codeM {M : Type} [Ops M] [Model M] (xs : Fin m→M) : ArithTemplate m→M
  | .eq p q=>codeTwoM 0 (p.codeM xs) (q.codeM xs)
  | .lt p q=>codeTwoM 1 (p.codeM xs) (q.codeM xs)
  | .imp p q=>codeTwoM 3 (p.codeM xs) (q.codeM xs)
  | .neg p=>codeOneM 4 (p.codeM xs)

def meaning {M : Type} [Ops M] [Model M] (xs : Fin m→M) : ArithTemplate m→Prop
  | .eq p q=>p.meaning xs=q.meaning xs
  | .lt p q=>p.meaning xs<ₚq.meaning xs
  | .imp p q=>p.meaning xs→q.meaning xs
  | .neg p=>¬p.meaning xs

theorem codeModel {M : Type} [Ops M] [Model M] (p : ArithTemplate m) (gs : Fin m→PR k) (xs : Fin k→M) :
    eval (p.compile gs).code xs=p.codeM (fun i=>eval (gs i) xs) := by
  induction p with
  | eq p q=>simp only [compile,QFCode.code,code2Model,codeM,TermTemplate.codeModel]
  | lt p q=>simp only [compile,QFCode.code,code2Model,codeM,TermTemplate.codeModel]
  | imp p q ih jh=>simp only [compile,QFCode.code,code2Model,codeM,ih,jh]
  | neg p ih=>simp only [compile,QFCode.code,code1Model,codeM,ih]

theorem meaningModel {M : Type} [Ops M] [Model M] (p : ArithTemplate m) (gs : Fin m→PR k) (a : PR k) (xs : Fin k→M) :
    (p.compile gs).meaning a xs ↔ p.meaning (fun i=>termEvalM (eval a xs) (eval (gs i) xs)) := by
  induction p with
  | eq p q=>simp only [compile,QFCode.meaning,meaning,TermTemplate.codeModel,TermTemplate.meaningModel]
  | lt p q=>simp only [compile,QFCode.meaning,meaning,TermTemplate.codeModel,TermTemplate.meaningModel]
  | imp p q ih jh=>simp only [compile,QFCode.meaning,meaning,ih,jh]
  | neg p ih=>simp only [compile,QFCode.meaning,meaning,ih]

theorem validTerms (p : ArithTemplate m) (gs : Fin m→PR k) (ts : Fin k→Term)
    (valid : ∀ i,D T Γ ((termValid (gs i)).compile ts)) :
    ∀ t∈(p.compile gs).terms,D T Γ ((termValid t).compile ts) := by
  induction p with
  | eq p q | lt p q =>
    intro r hr
    simp only [compile,QFCode.terms,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact p.validCode gs ts valid
    · exact q.validCode gs ts valid
  | imp p q ih jh=>
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact ih _ h
    · exact jh _ h
  | neg p ih=>exact ih

theorem truthFromModels {R S : Nat} (p : ArithTemplate m) (gs : Fin m→PR k) (a b : PR k) (ts : Fin k→Term)
    (h : InstanceRules T Γ R S) (valid : ∀ i,D T Γ ((termValid (gs i)).compile ts))
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,p.meaning xs) :
    D T Γ ((satCode S (p.compile gs).code a b).compile ts) :=
  QFCode.truthFromModels (p.compile gs) a b ts h (p.validTerms gs ts valid)
    (fun M _ _ xs=>(p.meaningModel gs a xs).mpr (law M _))
end ArithTemplate

#print axioms ArithTemplate.truthFromModels
end L2Logic.CodedOmega.Literal.L2Transfer
