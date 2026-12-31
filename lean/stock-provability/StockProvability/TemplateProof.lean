import StockProvability.FormulaTemplate
import FiniteOrderAnalysis.Internal.ApertureDiagramExact


/-! Exact closed formula templates and arbitrary internal numeral instantiation
for the literal source proof checker. -/
namespace StockProvability.TemplateProof
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent
open StockProvability.FormulaTemplate StockProvability.RawProofTools
open StockProvability.Numerals StockProvability.InternalInstantiation
open StockProvability.CanonicalInstantiation StockProvability.Logic
open StockProvability.ModusPonens
open Z3Source (Fm SortTy)
variable {M : Type} [Ops M] [Model M]

structure Certified (c a : M) where
  canonical : normF a=a
  wellScoped : wfM c a≠Z
  certificate : Checked c Z (single a)

noncomputable def fixed (g : Nat) (a : Sentence (g+2)) (h : Prov a) :
    Certified (initEnv (lit (g+2) : M)) (lit (Walk.form a.form)) :=
  ⟨StockProvability.LiteralEvaluation.fixedForm _,
    wfClosed _ _,StockProvability.RawUniversal.fixed _ _ h⟩

def forallValue {c a : M} (n : M) (hc : ContextOK c)
    (p : Certified c (bin 7 Z a)) :
    Certified c (substM Z Z (pairN Z (quote n)) a) :=
  ⟨normSubForm a Z n (allCanonical p.canonical),
   instantiate hc (termWf c n (allWf p.wellScoped).1) (allWf p.wellScoped).2,
   forallNum n hc p.canonical p.wellScoped p.certificate⟩

def allVec : Nat → Fm → Fm
  | 0,f => f
  | n+1,f => .all .nat (allVec n f)

def pushValue (n : M) (env : Nat→Atom M) : Nat→Atom M
  | 0 => .value n
  | i+1 => env i

omit [Ops M] [Model M] in
theorem pushValue_eq (n : M) (env : Nat→Atom M) :
    sub 0 n (up env) = pushValue n env := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases h : env i <;> simp [StockProvability.FormulaTemplate.sub,up,pushValue,h,raiseAtom,substituteAtom]

def valueEnv : List M → (Nat→Atom M) → Nat→Atom M
  | [],env => env
  | n::ns,env => valueEnv ns (pushValue n env)

noncomputable def instantiateVec {c : M} (hc : ContextOK c) (ns : List M) (f : Fm)
    (env : Nat→Atom M) (p : Certified c (formCode env (allVec ns.length f))) :
    Certified c (formCode (valueEnv ns env) f) := by
  induction ns generalizing env with
  | nil => exact p
  | cons n ns ih =>
    have q : Certified c (bin 7 Z (formCode (up env) (allVec ns.length f))) := p
    have r := forallValue n hc q
    have e := formSub 0 n (up env) (allVec ns.length f)
    rw [pushValue_eq] at e
    rw [show (lit 0 : M)=Z from rfl] at e
    rw [e] at r
    exact ih (pushValue n env) r

noncomputable def specialize (g : Nat) (ns : List M) (f : Fm)
    (h : (allVec ns.length f).wf (Z3Source.Ctx.empty (g+2))=true)
    (p : Prov (⟨allVec ns.length f,h⟩ : Sentence (g+2))) :
    Certified (initEnv (lit (g+2) : M)) (formCode (valueEnv ns Atom.var) f) := by
  apply instantiateVec (initOK _) ns f _
  rw [formIdentity]
  exact fixed g ⟨_,h⟩ p

#print axioms forallValue
#print axioms instantiateVec
#print axioms specialize
end StockProvability.TemplateProof


/-! Source-level universal closures of finite numerical formula templates.
The formulas remain in the actual source calculus (including the
least-relation set quantifier in PR graph formulas). -/
namespace StockProvability.TemplateClosure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names
open StockProvability.TemplateProof StockProvability.Logic
variable {k : Nat}

theorem allVecShape (hk : 2≤k) (n : Nat) {f : Fm} (s : Shape k f) :
    Shape k (allVec n f) := by
  induction n with
  | zero => exact s
  | succ n ih => exact ⟨by change 0<k; omega,ih⟩

theorem allVecPlane {f : Fm} (n : Nat) (p : Plane f) : Plane (allVec n f) := by
  induction n with
  | zero => exact p
  | succ n ih => exact Plane.every ih

theorem allVecOK {f : Fm} (n r m : Nat) (h : FormOK (n+m) r f) :
    FormOK n r (allVec m f) := by
  induction m generalizing n with
  | zero => exact h
  | succ m ih =>
    apply allN
    exact ih (n+1) (by rw [Nat.add_right_comm]; exact h)

theorem closedVec {f : Fm} (hk : 2≤k) (n : Nat) (p : Plane f) (h : FormOK n 0 f) :
    (allVec n f).wf (Ctx.empty k)=true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  refine (allVecPlane n p 0 0 (List.replicate j 0)).trans ?_
  exact allVecOK 0 0 n (by simpa only [Nat.zero_add] using h)

theorem allVec_succ_tail (n : Nat) (f : Fm) :
    allVec (n+1) f=allVec n (.all .nat f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fm.all .nat (allVec (n+1) f)=Fm.all .nat (allVec n (.all .nat f))
    rw [ih]

theorem allVecTruth (M : Henkin k) (hk : 2≤k) (n : Nat) {f : Fm}
    (s : Shape k f) :
    M.truth (allVec n f) ↔ ∀ xs : Terms n, M.truth (Assign.fm (env xs) f) := by
  induction n generalizing f with
  | zero =>
    simp only [allVec,env,Assign.fm_embed,Ren.id_fm]
    exact ⟨fun t _ => t,fun t => t Fin.elim0⟩
  | succ j ih =>
    have d : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0<2) hk
    have u (z : Terms j) :
        M.truth (Assign.fm (env z) (.all .nat f)) ↔
        ∀ x, M.truth (Assign.fm (env (terms x z)) f) := by
      refine Says.everyN (x := Assign.fm (Assign.up (env z) .nat) f)
        (F := fun x => M.truth (Assign.fm (env (terms x z)) f)) (fun x _ => ?_)
        (Shape.ready ⟨d,s.assign _⟩)
      rw [envOpen]
      rfl
    rw [allVec_succ_tail,ih (f:=.all .nat f) ⟨d,s⟩]
    constructor
    · intro h z
      have w := (u (tail z)).mp (h (tail z)) (z 0)
      rw [←unfoldTerms z] at w
      exact w
    · intro h z
      exact (u z).mpr (fun x => h (terms x z))

#print axioms closedVec
#print axioms allVecTruth
end StockProvability.TemplateClosure


/-! Logic over already verified raw formula codes, independent of a
standard formula witness. -/
namespace StockProvability.TemplateLogic
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open StockProvability.RawProofTools StockProvability.TemplateProof
open StockProvability.Numerals
variable {M : Type} [Ops M] [Model M]

theorem binCanonical {j : Nat} (hj : j=4 ∨ j=5) {a b : M} :
    normF (bin j a b)=bin j a b ↔ normF a=a ∧ normF b=b := by
  rcases hj with rfl|rfl <;>
    unfold bin <;> rw [formShape (by decide)] <;>
    simp only [FormData,fstPair,sndPair,Aperture.PRA.Finite.Checker.pairEq,true_and]

theorem binWf {j : Nat} (hj : j=4 ∨ j=5) {c a b : M} :
    wfM c (bin j a b)≠Z ↔ wfM c a≠Z ∧ wfM c b≠Z := by
  rcases hj with rfl|rfl <;> unfold bin <;>
    apply wfBinary (Exec.ltLit (by decide)) (Exec.ltLit (by decide))

def conjunction {c a b : M} (p : Certified c a) (q : Certified c b) :
    Certified c (bin 5 a b) :=
  ⟨(binCanonical (Or.inr rfl)).mpr ⟨p.canonical,q.canonical⟩,
    (binWf (Or.inr rfl)).mpr ⟨p.wellScoped,q.wellScoped⟩,
    andRight p.certificate q.certificate⟩

def mp {c a b : M} (p : Certified c (bin 4 a b)) (q : Certified c a) :
    Certified c b :=
  let cb := ((binCanonical (Or.inl rfl)).mp p.canonical).2
  let wb := ((binWf (Or.inl rfl)).mp p.wellScoped).2
  ⟨cb,wb,StockProvability.RawUniversal.mp cb wb p.canonical p.wellScoped p.certificate q.certificate⟩

def numeralReflexive (c y : M) (sort : Z <ₚ F c) :
    Certified c (equality Z (pairN Z (quote y)) (pairN Z (quote y))) := by
  let t := pairN Z (quote y)
  have ct := termCanonical y
  have wt := termWf c y sort
  have can : normF (equality Z t t)=equality Z t t := by
    unfold equality bin
    rw [formShape (by decide : 1≤8)]
    simp only [FormData,fstPair,sndPair,Aperture.PRA.Finite.Checker.pairEq,true_and]
    exact ⟨ct,ct⟩
  have wf : wfM c (equality Z t t)≠Z := by
    unfold equality bin
    exact (wfEq c Z t t).mpr ⟨⟨sort,wt⟩,wt⟩
  exact ⟨can,wf,eqRefl c t ct sort wt⟩

#print axioms conjunction
#print axioms mp
#print axioms numeralReflexive
end StockProvability.TemplateLogic

