import StockProvability.TemplateProof
import GradedClocks.Internal.ApertureFormula


/-! Naturality of the actual least-relation PR graph encoding under
arbitrary-model numerical formula templates. No alternative graph
representation is used. -/
namespace StockProvability.GraphTemplate
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Formula
open Z3Source (NumTm Fm SortTy)
open StockProvability.FormulaTemplate StockProvability.Numerals
open Exec (ltLit large)
variable {M : Type} [Ops M] [Model M]

theorem atomLift (a : Atom M) : nLift Z (atomCode a)=atomCode (raiseAtom a) := by
  cases a with
  | value n => exact quoteLift _ _
  | var i => rw [atomCode,liftVar,large (leZ _)]; rfl

theorem numLift (e : Nat→Atom M) (t : NumTm) :
    numCode (up e) (t.lift 0)=nLift Z (numCode e t) := by
  induction t with
  | var i =>
    change atomCode (up e (if i<0 then i else i+1)) = _
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact (atomLift (e i)).symm
  | zero => rw [NumTm.lift,numCode,numCode,liftZero]
  | succ a ih => rw [NumTm.lift,numCode,numCode,liftSucc,ih]
  | add a b ih jh => rw [NumTm.lift,numCode,numCode,liftOp (ltLit (show 2<3 by decide)),ih,jh]
  | mul a b ih jh => rw [NumTm.lift,numCode,numCode,liftOp (ltLit (show 2<4 by decide)),ih,jh]

def under : Nat → (Nat→Atom M) → Nat→Atom M
  | 0,e => e
  | n+1,e => up (under n e)

theorem shiftCongr {e f : Nat→Atom M} {x y : NumTm}
    (h : numCode e x=numCode f y) (n : Nat) :
    numCode (under n e) (shift n x)=numCode (under n f) (shift n y) := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [under,shift,numLift,ih]

omit [Ops M] [Model M] in
theorem underVar (n i : Nat) (e : Nat→Atom M) (hi : i<n) :
    under n e i=.var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change raiseAtom (under n e i)=_
      rw [ih i (by omega)]
      rfl

omit [Model M] in
theorem boundEq {e f : Nat→Atom M} {n i : Nat} (hi : i<n) :
    numCode (under n e) (.var i)=numCode (under n f) (.var i) := by
  simp only [numCode,underVar _ _ _ hi]

def wrap : Nat → M → M
  | 0,a => a
  | n+1,a => bin 8 Z (wrap n a)

omit [Model M] in
theorem wrapInner (n : Nat) (a : M) : wrap n (bin 8 Z a)=wrap (n+1) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrap,ih,wrap]; rfl

omit [Model M] in
theorem exCode (n : Nat) (e : Nat→Atom M) (f : Fm) :
    formCode e (exVec n f)=wrap n (formCode (under n e) f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change formCode e (exVec n (.ex .nat f))=_
    rw [ih]
    change wrap n (bin 8 Z (formCode (up (under n e)) f))=_
    rw [wrapInner]
    rfl

omit [Model M] in
theorem joinCongr {n : Nat} {e f : Nat→Atom M} {a b : Fin n→Fm}
    (h : ∀ i, formCode e (a i)=formCode f (b i)) :
    formCode e (conjunction n a)=formCode f (conjunction n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [conjunction,formCode,h 0,ih (fun i => h i.succ)]

omit [Model M] in
theorem graphCongr {e f : Nat→Atom M} {x y z w : NumTm}
    (hx : numCode e x=numCode f y) (hy : numCode e z=numCode f w) :
    formCode e (graph x z)=formCode f (graph y w) := by
  simp only [graph,Fm.memN,formCode,termCode,numCode,hx,hy]

theorem representCongr {n : Nat} (p : PR n) {e f : Nat→Atom M}
    {xs ys : Terms n} {x y : NumTm}
    (hx : ∀ i, numCode e (xs i)=numCode f (ys i))
    (hy : numCode e x=numCode f y) :
    formCode e (represent p xs x)=formCode f (represent p ys y) := by
  induction p generalizing e f x y with
  | zero => simp only [represent,Fm.eqN,formCode,termCode,hy,numCode]
  | succ => simp only [represent,Fm.eqN,formCode,termCode,hy,numCode,hx]
  | proj i => simp only [represent,Fm.eqN,formCode,termCode,hy,hx]
  | @comp n m p ps ih jh =>
    rw [represent,represent,exCode,exCode]
    simp only [formCode]
    congr 2
    · apply joinCongr
      intro i
      exact jh i (fun j => shiftCongr (hx j) _) (boundEq i.isLt)
    · exact ih (fun i => boundEq i.isLt) (shiftCongr hy _)
  | @recN n b s ih jh =>
    simp only [represent,formCode,binderEnv,SortTy.real,ite_true,ite_false,
      show (SortTy.set SortTy.nat) ≠ SortTy.nat from by decide]
    have hb := ih (e:=up e) (f:=up f)
      (xs:=fun i=>shift 1 (xs i.succ)) (ys:=fun i=>shift 1 (ys i.succ))
      (x:=.var 0) (y:=.var 0) (fun i=>shiftCongr (hx i.succ) 1) rfl
    have hs := jh (e:=under 3 e) (f:=under 3 f)
      (xs:=terms (.var 1) (terms (.var 2) (fun i=>shift 3 (xs i.succ))))
      (ys:=terms (.var 1) (terms (.var 2) (fun i=>shift 3 (ys i.succ))))
      (x:=.var 0) (y:=.var 0)
      (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact shiftCongr (hx i.succ) 3) rfl
    have hfin := graphCongr (hx 0) hy
    have hb0 : formCode (up e) (graph .zero (.var 0)) =
        formCode (up f) (graph .zero (.var 0)) := rfl
    have hs0 : formCode (under 3 e) (graph (.var 2) (.var 1)) =
        formCode (under 3 f) (graph (.var 2) (.var 1)) := rfl
    have hs1 : formCode (under 3 e) (graph (.succ (.var 2)) (.var 0)) =
        formCode (under 3 f) (graph (.succ (.var 2)) (.var 0)) := rfl
    simp only [under] at hs hs0 hs1
    rw [hb,hb0,hs,hs0,hs1,hfin]

#print axioms representCongr
end StockProvability.GraphTemplate


/-! Finite numerical environments, graph encoding and exact specialization
of a standard universal theorem to arbitrary internal model numerals. -/
namespace StockProvability.GraphCode
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Formula
open Z3Source (NumTm Fm)
open StockProvability.FormulaTemplate StockProvability.TemplateProof
open StockProvability.TemplateClosure StockProvability.GraphTemplate
open StockProvability.Logic
open StockProvability.Numerals
variable {M : Type} [Ops M] [Model M]

def envOf : (n : Nat) → (Fin n→M) → Nat→Atom M
  | 0,_ => Atom.var
  | n+1,xs => pushValue (xs 0) (envOf n (fun i => xs i.succ))

omit [Model M] [Ops M] in
theorem envOfVal {n : Nat} (xs : Fin n→M) (i : Fin n) :
    envOf n xs i=.value (xs i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => xs j.succ) i

def values : (n : Nat) → (Fin n→M) → List M
  | 0,_ => []
  | n+1,xs => values n (fun i=>xs i.succ) ++ [xs 0]

omit [Ops M] [Model M] in
theorem valuesLength (n : Nat) (xs : Fin n→M) : (values n xs).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [values,ih]

omit [Ops M] [Model M] in
theorem valueEnvAppend (xs ys : List M) (e : Nat→Atom M) :
    valueEnv (xs++ys) e=valueEnv ys (valueEnv xs e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons n ns ih => exact ih (pushValue n e)

omit [Ops M] [Model M] in
theorem valueEnvExact (n : Nat) (xs : Fin n→M) :
    valueEnv (values n xs) Atom.var=envOf n xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [values,valueEnvAppend,ih]; rfl

noncomputable def specializeFin (g n : Nat) (xs : Fin n→M) (f : Fm)
    (h : (allVec n f).wf (Z3Source.Ctx.empty (g+2))=true)
    (p : Prov (⟨allVec n f,h⟩ : Sentence (g+2))) :
    Certified (initEnv (lit (g+2) : M)) (formCode (envOf n xs) f) := by
  have h' : (allVec (values n xs).length f).wf (Z3Source.Ctx.empty (g+2))=true := by
    simpa only [valuesLength] using h
  have p' : Prov (⟨allVec (values n xs).length f,h'⟩ : Sentence (g+2)) := by
    unfold Prov at *
    simpa only [valuesLength] using p
  rw [←valueEnvExact]
  exact specialize g (values n xs) f h' p'

def graphTemplate {n : Nat} (p : PR n) : Fm :=
  represent p (fun i=>.var (i.val+1)) (.var 0)

def graphCode {n : Nat} (p : PR n) (xs : Fin n→M) (y : M) : M :=
  formCode (envOf (n+1) (Fin.cases y xs)) (graphTemplate p)

theorem graphCodeEq {n : Nat} (p : PR n) (xs : Fin n→M) (y : M)
    (e : Nat→Atom M) (ts : Terms n) (t : NumTm)
    (hx : ∀ i, numCode e (ts i)=quote (xs i))
    (hy : numCode e t=quote y) :
    formCode e (represent p ts t)=graphCode p xs y := by
  unfold graphCode graphTemplate
  apply representCongr
  · intro i
    rw [hx i]
    change quote (xs i)=atomCode (envOf (n+1) (Fin.cases y xs) i.succ)
    rw [envOfVal]
    rfl
  · rw [hy]
    rfl

#print axioms specializeFin
#print axioms graphCodeEq
end StockProvability.GraphCode

