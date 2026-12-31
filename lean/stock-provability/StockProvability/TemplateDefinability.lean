import StockProvability.GraphRules
import FiniteOrderAnalysis.Internal.ApertureDiagramPredicate


/-! Definability of the concrete encoded formula template in every
source Henkin model; induction is applied only to witnessed formulas. -/
namespace StockProvability.TemplateDefinable
open Z3Source (NumTm Tm Fm SortTy)
open Z3Source.Diagram Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open StockProvability.FormulaTemplate StockProvability.Numerals
noncomputable section
variable {B : Base} {Y : Type} {a : Y→Z3Source.Diagram.Assign.Map} {f h : Y→Q B}

theorem fixed (rich : Rich a) (x : Q B) : Term a (fun _ => x) := Term.fixed rich x

theorem pairTerm (u : Term a f) (v : Term a h) :
    Term a (fun y => pairN (f y) (h y)) := by
  have p := Term.two (Aperture.Code.pair (.proj 0) (.proj 1)) u v
  have e : (fun y => Numerics.two (Aperture.Code.pair (.proj 0) (.proj 1)) (f y) (h y)) =
      (fun y => pairN (f y) (h y)) := by
    funext y
    change at2 (Aperture.Code.pair (.proj 0) (.proj 1)) (f y) (h y) = _
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  exact e ▸ p

def AtomTerm (a : Y→Z3Source.Diagram.Assign.Map) (v : Y→Atom (Q B)) : Prop :=
  (∃ i, ∀ y, v y=.var i) ∨ ∃ f, Term a f ∧ ∀ y, v y=.value (f y)

theorem atomTerm (rich : Rich a) {v : Y→Atom (Q B)} (s : AtomTerm a v) :
    Term a (fun y => atomCode (v y)) := by
  rcases s with ⟨i,e⟩ | ⟨f,t,e⟩
  · have q : (fun y => atomCode (v y)) = fun _ => pairN Z (Aperture.PRA.lit i) := by
      funext y; rw [e]; rfl
    rw [q]; exact fixed rich _
  · have q : (fun y => atomCode (v y)) = fun y => Numerics.one StockProvability.NumeralCode.numeralCode (f y) := by
      funext y; rw [e]; rfl
    rw [q]; exact Term.one _ t

theorem raised {v : Y→Atom (Q B)} (s : AtomTerm a v) :
    AtomTerm a (fun y => raiseAtom (v y)) := by
  rcases s with ⟨i,e⟩ | ⟨f,t,e⟩
  · exact Or.inl ⟨i+1,fun y => by simp only [e,raiseAtom]⟩
  · exact Or.inr ⟨f,t,fun y => by simp only [e,raiseAtom]⟩

theorem upTerm {e : Y→Nat→Atom (Q B)} (h : ∀ i, AtomTerm a (fun y => e y i)) (i : Nat) :
    AtomTerm a (fun y => up (e y) i) := by
  cases i with
  | zero => exact Or.inl ⟨0,fun _ => rfl⟩
  | succ i => exact raised (h i)

theorem numTerm (rich : Rich a) {e : Y→Nat→Atom (Q B)}
    (h : ∀ i, AtomTerm a (fun y => e y i)) (n : NumTm) :
    Term a (fun y => numCode (e y) n) := by
  induction n with
  | var i => exact atomTerm rich (h i)
  | zero => exact fixed rich _
  | succ n ih => exact pairTerm (fixed rich _) ih
  | add n m ih jh => exact pairTerm (fixed rich _) (pairTerm ih jh)
  | mul n m ih jh => exact pairTerm (fixed rich _) (pairTerm ih jh)

theorem termTerm (rich : Rich a) {e : Y→Nat→Atom (Q B)}
    (h : ∀ i, AtomTerm a (fun y => e y i)) (t : Tm) :
    Term a (fun y => termCode (e y) t) := by
  cases t with
  | num n => exact pairTerm (fixed rich _) (numTerm rich h n)
  | setVar s i => exact fixed rich _

theorem binderTerm {e : Y→Nat→Atom (Q B)}
    (h : ∀ i, AtomTerm a (fun y => e y i)) (s : SortTy) (i : Nat) :
    AtomTerm a (fun y => binderEnv s (e y) i) := by
  by_cases hs : s=.nat
  · simp only [binderEnv,hs,ite_true]; exact upTerm h i
  · simp only [binderEnv,ite_eq_right hs]; exact h i

theorem formTerm (rich : Rich a) {e : Y→Nat→Atom (Q B)}
    (h : ∀ i, AtomTerm a (fun y => e y i)) (f : Fm) :
    Term a (fun y => formCode (e y) f) := by
  induction f generalizing e with
  | bot => exact fixed rich _
  | eq s x y =>
    exact pairTerm (fixed rich _) (pairTerm (fixed rich _)
      (pairTerm (termTerm rich h x) (termTerm rich h y)))
  | mem s x y =>
    exact pairTerm (fixed rich _) (pairTerm (fixed rich _)
      (pairTerm (termTerm rich h x) (termTerm rich h y)))
  | neg f ih => exact pairTerm (fixed rich _) (ih h)
  | imp f g ih jh => exact pairTerm (fixed rich _) (pairTerm (ih h) (jh h))
  | and f g ih jh => exact pairTerm (fixed rich _) (pairTerm (ih h) (jh h))
  | or f g ih jh => exact pairTerm (fixed rich _) (pairTerm (ih h) (jh h))
  | all s f ih => exact pairTerm (fixed rich _) (pairTerm (fixed rich _) (ih (binderTerm h s)))
  | ex s f ih => exact pairTerm (fixed rich _) (pairTerm (fixed rich _) (ih (binderTerm h s)))

#print axioms pairTerm
#print axioms formTerm
end
end StockProvability.TemplateDefinable


/-! Existence of a literal canonical, well-scoped checked proof is a
definable predicate of arbitrary internal formula codes in any
source Henkin quotient. -/
namespace StockProvability.CertificateDefinable
open Z3Source.Diagram Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.PRA Aperture.Code
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent DescentReview
open StockProvability.TemplateProof StockProvability.TemplateDefinable
open StockProvability.RawProofTools
noncomputable section
variable {B : Base} {Y : Type} {a : Y→Z3Source.Diagram.Assign.Map} {f p : Y→Q B}

def ctx (g : Nat) : Q B := initEnv (lit (g+2))

theorem wfTerm (g : Nat) (h : Term a f) : Term a (fun y => wfM (ctx (B:=B) g) (f y)) := by
  have e : (fun y => Numerics.one (Q.wf (Q.emptyCtx (constant (g+2))) (.proj 0)) (f y)) =
      (fun y => wfM (ctx (B:=B) g) (f y)) := by
    funext y
    change at1 (Q.wf (Q.emptyCtx (constant (g+2))) (.proj 0)) (f y)=_
    unfold at1
    rw [wfE,envAt,constE,Equations.proj]
    rfl
  exact e ▸ Term.one _ h

theorem inferTerm (g : Nat) (h : Term a p) : Term a (fun y => infer (ctx (B:=B) g) (p y)) := by
  have e : (fun y => Numerics.one (Q.inferAt (Q.emptyCtx (constant (g+2))) (.proj 0)) (p y)) =
      (fun y => infer (ctx (B:=B) g) (p y)) := by
    funext y
    change at1 (Q.inferAt (Q.emptyCtx (constant (g+2))) (.proj 0)) (p y)=_
    unfold at1
    rw [inferAt,envAt,constE,Equations.proj]
    rfl
  exact e ▸ Term.one _ h

theorem nextTerm (h : Term a f) : Term a (fun y=>Aperture.PRA.S (f y)) := by
  simpa only [praSucc] using Term.next h

theorem targetTerm (rich : Rich a) (h : Term a f) :
    Term a (fun y => Aperture.PRA.S (pairN Z (single (f y)))) :=
  nextTerm (pairTerm (fixed rich _) (nextTerm (pairTerm h (fixed rich _))))

theorem canonicalFormula (h : Term a f) : Form B.table a (fun y => normF (f y)=f y) :=
  same (Term.one Q.normForm h) h

theorem wellScopedFormula (g : Nat) (rich : Rich a) (h : Term a f) :
    Form B.table a (fun y => wfM (ctx (B:=B) g) (f y)≠Z) :=
  Form.neg (same (wfTerm g h) (fixed rich _))

theorem proofFormula (g : Nat) (rich : Rich a) (h : Term a f) :
    Form B.table a (fun y => Nonempty (Checked (ctx (B:=B) g) Z (single (f y)))) := by
  have ee : Form B.table a (fun y => ∃ p : Q B,
      recognized p ∧ infer (ctx (B:=B) g) p=Aperture.PRA.S (pairN Z (single (f y)))) := by
    apply someQ (a:=a)
    apply Form.conj
    · exact same (Term.one Q.normProof (Term.here B a)) (Term.here B a)
    · exact same (inferTerm g (Term.here B a)) (targetTerm (rich.next .nat) h.old)
  exact ee.iffOf fun y => ⟨fun ⟨p,c,h⟩ => ⟨⟨p,c,h⟩⟩,fun ⟨p⟩ => ⟨p.code,p.canonical,p.checked⟩⟩

theorem certifiedFormula (g : Nat) (rich : Rich a) (h : Term a f) :
    Form B.table a (fun y => Nonempty (Certified (ctx (B:=B) g) (f y))) := by
  apply (Form.conj (canonicalFormula h)
    (Form.conj (wellScopedFormula g rich h) (proofFormula g rich h))).iffOf
  intro y
  exact ⟨fun ⟨c,w,⟨p⟩⟩ => ⟨⟨c,w,p⟩⟩,fun ⟨p⟩ => ⟨p.canonical,p.wellScoped,⟨p.certificate⟩⟩⟩

#print axioms certifiedFormula
end
end StockProvability.CertificateDefinable


namespace StockProvability.GraphDefinable
open Z3Source.Diagram Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.PRA
open StockProvability.FormulaTemplate StockProvability.TemplateDefinable
open StockProvability.GraphCode StockProvability.GraphRules
open StockProvability.CertificateDefinable
noncomputable section
variable {B : Base} {Y : Type} {a : Y→Z3Source.Diagram.Assign.Map}

theorem envTerm {n : Nat} {xs : Y→Fin n→Q B}
    (h : ∀ i, Term a (fun y=>xs y i)) (i : Nat) :
    AtomTerm a (fun y=>envOf n (xs y) i) := by
  induction n generalizing i with
  | zero => exact Or.inl ⟨i,fun _=>rfl⟩
  | succ n ih =>
    cases i with
    | zero => exact Or.inr ⟨fun y=>xs y 0,h 0,fun _=>rfl⟩
    | succ i => exact ih (fun j=>h j.succ) i

theorem graphCodeTerm {n : Nat} (p : PR n) (rich : Rich a)
    {xs : Y→Fin n→Q B} {z : Y→Q B}
    (h : ∀ i, Term a (fun y=>xs y i)) (hz : Term a z) :
    Term a (fun y=>graphCode p (xs y) (z y)) := by
  unfold graphCode
  apply formTerm rich
  apply envTerm
  intro i
  cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact h i

theorem graphCertificateFormula {n : Nat} (g : Nat) (p : PR n) (rich : Rich a)
    {xs : Y→Fin n→Q B} {z : Y→Q B}
    (h : ∀ i, Term a (fun y=>xs y i)) (hz : Term a z) :
    Form B.table a (fun y=>Nonempty (GCertified g p (xs y) (z y))) :=
  certifiedFormula g rich (graphCodeTerm p rich h hz)

#print axioms graphCertificateFormula
end
end StockProvability.GraphDefinable

