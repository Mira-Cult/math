import StockProvability.TemplateDefinability
import StockProvability.ModusPonens
import StockProvability.ModelTransfer


/-! Internal representability-to-provability for every fixed finite PR
program, in every source Henkin arithmetic quotient. The induction
predicate is explicitly source-definable; no induction over arbitrary
external model predicates is used. -/
namespace StockProvability.PRGraphProof
open Aperture.Bridge Aperture.PRA
open Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open StockProvability.GraphRules StockProvability.GraphDefinable StockProvability.CompRule
noncomputable section

theorem recEquationProof (g : Nat) (B : Base) {n : Nat} (b : PR n) (s : PR (n+2))
    (hb : ∀ xs, Nonempty (GCertified g b xs (Numerics.eval B b xs)))
    (hs : ∀ xs, Nonempty (GCertified g s xs (Numerics.eval B s xs)))
    (ys : Args B n) (x : Q B) :
    Nonempty (GCertified g (.recN b s) (addArg x ys)
      (Numerics.eval B (.recN b s) (addArg x ys))) := by
  let P (i : Q B) := Nonempty (GCertified g (.recN b s) (addArg i ys)
    (Numerics.eval B (.recN b s) (addArg i ys)))
  change P x
  have hd : Predicate B P := by
    have ht (j : Fin (n+1)) : Term (ext .nat base)
        (fun y : Z3Source.NumTm × Unit => addArg (Numerics.lit B y.1) ys j) := by
      cases j using Fin.cases with
      | zero => exact Term.here B base
      | succ j => exact Term.fixed (root.next .nat) (ys j)
    have he : Term (ext .nat base) (fun y : Z3Source.NumTm × Unit =>
        Numerics.eval B (.recN b s) (addArg (Numerics.lit B y.1) ys)) :=
      Term.application (.recN b s) ht
    exact graphCertificateFormula g (.recN b s) (root.next .nat) ht he
  apply inductionQ hd _ _ x
  · unfold P
    rw [evBase]
    rw [←praZero B]
    exact ⟨recBase g b s ys _ (Classical.choice (hb ys))⟩
  · intro i hi
    unfold P at hi ⊢
    rw [evStep]
    let r := Numerics.eval B (.recN b s) (addArg i ys)
    let z := Numerics.eval B s (addArg r (addArg i ys))
    rw [←praSucc]
    exact ⟨recStep g b s ys i r z (Classical.choice hi)
      (Classical.choice (hs (addArg r (addArg i ys))))⟩

#print axioms recEquationProof

theorem proofOfEvaluationQ (g : Nat) (B : Base) {n : Nat} (p : PR n) (xs : Args B n) :
    Nonempty (GCertified g p xs (Numerics.eval B p xs)) := by
  induction p with
  | zero =>
    rw [evZero,←praZero B]
    exact ⟨zeroRule g xs⟩
  | succ =>
    rw [evSucc,←praSucc]
    exact ⟨succRule g xs⟩
  | proj i =>
    rw [evProj]
    exact ⟨projRule g i xs⟩
  | comp p ps ih jh =>
    rw [evComp]
    let zs := fun i=>Numerics.eval B (ps i) xs
    exact ⟨compRule g p ps xs zs (Numerics.eval B p zs)
      (fun i=>Classical.choice (jh i xs)) (Classical.choice (ih zs))⟩
  | @recN n b s ih jh =>
    let ys : Args B n := fun i=>xs i.succ
    have shape : xs = addArg (xs 0) ys := by
      funext i; cases i using Fin.cases <;> rfl
    exact shape.symm ▸ recEquationProof g B b s ih jh ys (xs 0)

theorem proofOfEvaluation (g : Nat) (B : Base) {n : Nat} (p : PR n) (xs : Fin n→Q B) :
    Nonempty (GCertified g p xs (Aperture.PRA.eval p xs)) :=
  proofOfEvaluationQ g B p xs

#print axioms proofOfEvaluation
end
end StockProvability.PRGraphProof


/-! A fixed source theorem: any true represented computation of the
checker at a numerical argument implies the represented box sentence.
Its arbitrary internal numeral specialization is exact. -/
namespace StockProvability.PositiveSchema
open Aperture.Bridge Aperture.Formula Aperture.Names
open Aperture.PRA Aperture.PRA.Finite.Checker
open Aperture.Graded.PrimitiveDescent
open Z3Source Z3Source.Diagram
open StockProvability.GraphSchemas StockProvability.GraphCode StockProvability.GraphRules
open StockProvability.GraphTemplate StockProvability.FormulaTemplate StockProvability.TemplateProof
open StockProvability.TemplateLogic StockProvability.Numerals
open StockProvability.Logic StockProvability.Checker
open StockProvability.Representation

def graphPrem (q : PR 1) :=
  represent q (terms (.var 0) Fin.elim0) (.succ .zero)
def boxed (q : PR 1) : Fm := .neg (noAccept q)
def schemaForm (q : PR 1) :=
  Fm.imp (graphPrem q) (boxed q)

theorem boxPlane (q : PR 1) : Plane (boxed q) := by
  change Plane (.neg (.all .nat (.neg (graphPrem q))))
  intro n r t
  change (graphPrem q).wf ((n+1)::r::t)=(graphPrem q).wf [n+1,r,0]
  exact Plane.represented q _ _ (n+1) r t

theorem schemaPlane (q : PR 1) : Plane (schemaForm q) :=
  Plane.arrow (Plane.represented q _ _) (boxPlane q)

theorem premWf (q : PR 1) (n : Nat) (hn : 0<n) : FormOK n 0 (graphPrem q) := by
  apply representOK
  · intro i; cases i using Fin.cases with
    | zero => exact varOK hn
    | succ i => exact Fin.elim0 i
  · rfl

theorem schemaWf (q : PR 1) : FormOK 1 0 (schemaForm q) := by
  apply Aperture.Formula.implies (premWf q 1 (by decide))
  change FormOK 2 0 (graphPrem q)
  exact premWf q 2 (by decide)

theorem boxShape (g : Nat) (q : PR 1) :
    Shape (g+2) (boxed q) :=
  ⟨by change 0<g+2; omega,graphShape (by omega) q _ _⟩

theorem schemaShape (g : Nat) (q : PR 1) :
    Shape (g+2) (schemaForm q) :=
  ⟨graphShape (by omega) q _ _,boxShape g q⟩

theorem boxEnv (q : PR 1) (xs : Terms 1) :
    Assign.fm (env xs) (boxed q)=(boxed q) := by
  change Assign.fm (env xs) (.neg (.all .nat (.neg (graphPrem q))))=_
  simp only [Assign.fm,graphPrem,(numeric xs).up.form,Assign.num,assignTerms]
  have e : (fun i : Fin 0=>Assign.num (Assign.up (env xs) .nat).nv (Fin.elim0 i))=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [e]
  rfl

theorem schemaTruth (g : Nat) (q : PR 1) (A : Henkin (g+2)) (xs : Terms 1) :
    A.truth (Assign.fm (env xs) (schemaForm q)) := by
  unfold schemaForm
  rw [Assign.fm,boxEnv]
  apply (Says.arr (Says.same _) (Says.same _)
    (Shape.ready (x:=.imp _ _) ⟨(graphShape (by omega) q _ _).assign _,boxShape g q⟩)).mpr
  intro h
  change A.truth (.neg (noAccept q))
  apply (Says.neg (Says.same _) ⟨Ctx.empty (g+2),by simp [Ctx.empty],noAcceptWf (by omega) _⟩).mpr
  intro hn
  have e := (noAcceptSays A (by omega) q).mp hn
  unfold graphPrem at h
  simp only [(numeric xs).form,assignTerms,Assign.num] at h
  have ez : (fun i : Fin 0=>Assign.num (env xs).nv (Fin.elim0 i))=Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [ez] at h
  exact e _ h

variable {M : Type} [Ops M] [Model M]

theorem boxCode (q : PR 1) (e : Nat→StockProvability.FormulaTemplate.Atom M) :
    formCode e (boxed q)=lit (Walk.form (boxed q)) := by
  rw [←formIdentity]
  change formCode e (.neg (.all .nat (.neg (graphPrem q)))) =
    formCode StockProvability.FormulaTemplate.Atom.var (.neg (.all .nat (.neg (graphPrem q))))
  simp only [formCode,binderEnv,ite_true,graphPrem]
  have r : formCode (up e) (represent q (terms (.var 0) Fin.elim0) (.succ .zero)) =
      formCode (up StockProvability.FormulaTemplate.Atom.var) (represent q
        (terms (.var 0) Fin.elim0) (.succ .zero)) := by
    apply representCongr
    · intro i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    · rfl
  rw [r]

noncomputable def boxProof (g : Nat) (q : PR 1) (p : M)
    (h : GCertified g q (Fin.cases p Fin.elim0) O) :
    Certified (ctx (M:=M) g) (lit (Walk.form (boxed q))) := by
  let e := envOf 1 (Fin.cases p Fin.elim0)
  let cert := schema g 1 (Fin.cases p Fin.elim0) (schemaForm q)
    (schemaPlane q) (schemaWf q) (schemaShape g q) (schemaTruth g q)
  have hPrem : formCode e (graphPrem q)=graphCode q (Fin.cases p Fin.elim0) O := by
    apply graphCodeEq
    · intro i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    · change pairN (lit 2) (pairN O Z)=quote O
      rw [show (O:M)=S Z from rfl,quoteSucc,quoteZero]
      rfl
  have r : Certified (ctx g) (bin 4 (formCode e (graphPrem q)) (formCode e (boxed q))) := cert
  rw [hPrem,boxCode] at r
  exact mp r h

#print axioms boxProof
end StockProvability.PositiveSchema


/-! Positive introspection for the exact native numerical proof
checker, on arbitrary model proof codes, via internal PR graph proof
existence and literal raw source formula specialization. -/
namespace StockProvability.DerivabilityD3
open StockProvability.PRGraphProof StockProvability.PositiveSchema
open StockProvability.Logic StockProvability.Checker
open StockProvability.ModusPonens StockProvability.ModelTransfer
open Aperture.Bridge Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Graded.PrimitiveDescent
open Aperture.PRA Aperture.PRA.Finite.Checker
open StockProvability.TemplateProof
open StockProvability.RawProofTools

theorem rawBox (g : Nat) (B : Base) (q : PR 1) (p : Q B) (hp : at1 q p=O) :
    ∃ t : Q B, recognized t ∧
      infer (initEnv (Aperture.PRA.lit (g+2))) t=Aperture.PRA.S (pairN Z (single (Aperture.PRA.lit (Walk.form (boxed q))))) := by
  have h := proofOfEvaluation g B q (Fin.cases p Fin.elim0)
  change Nonempty (StockProvability.GraphRules.GCertified g q (Fin.cases p Fin.elim0) (at1 q p)) at h
  rw [hp] at h
  obtain ⟨h⟩ := h
  let t := boxProof g q p h
  refine ⟨t.certificate.code,t.certificate.canonical,?_⟩
  exact t.certificate.checked

#print axioms rawBox

theorem positiveLaw (g : Nat) : PositiveCheckerLaw g := by
  intro a B p hp
  obtain ⟨t,can,chk⟩ := rawBox g B (checker g a) p hp
  refine ⟨t,(accepted g (box g a) _).mpr ⟨can,?_⟩⟩
  exact chk

#print axioms positiveLaw
end StockProvability.DerivabilityD3

