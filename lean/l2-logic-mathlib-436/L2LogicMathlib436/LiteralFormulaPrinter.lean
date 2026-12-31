import L2LogicMathlib436.LiteralProofRows
import L2LogicMathlib436.FormulaPrinterPR

/-! The actual deterministic primitive-recursive graph formula printer 
is itself represented by transparent primitive-recursive syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge Aperture.Code

structure FCode (f : Nat→Form) where
  program : PR 1
  exact : ∀ n, unary program n=formCode (L2Logic.L2.ofPA (f n))

def FCode.ofEq {f g : Nat→Form} (c : FCode f) (h : ∀ n,f n=g n) : FCode g :=
  ⟨c.program,fun n=>(c.exact n).trans (congrArg (fun p=>formCode (L2Logic.L2.ofPA p)) (h n))⟩

structure TermCodeFamily where
  term : Nat→Term
  program : PR 1
  exact : ∀ e, unary program e=termCode (term e)
  fixedVars : ∀ e, (term e).vars=(term 0).vars

def TermCodeFamily.const (t : Term) : TermCodeFamily :=
  ⟨fun _=>t,constant (termCode t),fun _=>runConstant _ _,fun _=>rfl⟩

def TermCodeFamily.succ (t : TermCodeFamily) : TermCodeFamily :=
  ⟨fun e=>.succ (t.term e),tagOne 2 t.program,fun e=>by
    rw [unary,tagOneExact]
    exact congrArg (L2Logic.CodedOmega.pair 2) (t.exact e),t.fixedVars⟩

def TermCodeFamily.add (t u : TermCodeFamily) : TermCodeFamily :=
  ⟨fun e=>.add (t.term e) (u.term e),tagPair 3 t.program u.program,fun e=>by
    rw [unary,tagPairExact]
    change L2Logic.CodedOmega.pair 3 (L2Logic.CodedOmega.pair (unary t.program e) (unary u.program e))=_
    rw [t.exact,u.exact];rfl,fun e=>by simp [Term.vars,t.fixedVars e,u.fixedVars e]⟩

def TermCodeFamily.mul (t u : TermCodeFamily) : TermCodeFamily :=
  ⟨fun e=>.mul (t.term e) (u.term e),tagPair 4 t.program u.program,fun e=>by
    rw [unary,tagPairExact]
    change L2Logic.CodedOmega.pair 4 (L2Logic.CodedOmega.pair (unary t.program e) (unary u.program e))=_
    rw [t.exact,u.exact];rfl,fun e=>by simp [Term.vars,t.fixedVars e,u.fixedVars e]⟩

def numeralCodePR : PR 1 := .recN (constant (termCode .zero)) (tagOne 2 (.proj 0))
theorem numeralCodeExact (n : Nat) : unary numeralCodePR n=termCode (.num n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (tagOne 2 (.proj 0) : PR 2).eval (cons (unary numeralCodePR n) (cons n Fin.elim0))=_
    rw [tagOneExact]
    change L2Logic.CodedOmega.pair 2 (unary numeralCodePR n)=_
    rw [ih];rfl

def TermCodeFamily.number : TermCodeFamily :=
  ⟨Term.num,numeralCodePR,numeralCodeExact,fun e=>by induction e <;> simp_all [Term.num,Term.vars]⟩

def fConst (p : Form) : FCode (fun _=>p) :=
  ⟨constant (formCode (L2Logic.L2.ofPA p)),fun _=>runConstant _ _⟩

def fEq (t u : TermCodeFamily) : FCode (fun e=>.eq (t.term e) (u.term e)) :=
  ⟨tagPair 0 t.program u.program,fun e=>by
    rw [unary,tagPairExact]
    change L2Logic.CodedOmega.pair 0 (L2Logic.CodedOmega.pair (unary t.program e) (unary u.program e))=_
    rw [t.exact,u.exact];rfl⟩
def fLt (t u : TermCodeFamily) : FCode (fun e=>.lt (t.term e) (u.term e)) :=
  ⟨tagPair 1 t.program u.program,fun e=>by
    rw [unary,tagPairExact]
    change L2Logic.CodedOmega.pair 1 (L2Logic.CodedOmega.pair (unary t.program e) (unary u.program e))=_
    rw [t.exact,u.exact];rfl⟩
def fImp {f g : Nat→Form} (hf : FCode f) (hg : FCode g) : FCode (fun e=>.imp (f e) (g e)) :=
  ⟨tagPair 3 hf.program hg.program,fun e=>by
    rw [unary,tagPairExact]
    change L2Logic.CodedOmega.pair 3 (L2Logic.CodedOmega.pair (unary hf.program e) (unary hg.program e))=_
    rw [hf.exact,hg.exact];rfl⟩
def fNeg {f : Nat→Form} (hf : FCode f) : FCode (fun e=>.neg (f e)) :=
  ⟨tagOne 4 hf.program,fun e=>by
    rw [unary,tagOneExact]
    change L2Logic.CodedOmega.pair 4 (unary hf.program e)=_
    rw [hf.exact];rfl⟩
def fAll (x : Nat) {f : Nat→Form} (hf : FCode f) : FCode (fun e=>.all x (f e)) :=
  ⟨tagPair 5 (constant x) hf.program,fun e=>by
    rw [unary,tagPairExact,runConstant]
    change L2Logic.CodedOmega.pair 5 (L2Logic.CodedOmega.pair x (unary hf.program e))=_
    rw [hf.exact];rfl⟩
def fAnd {f g : Nat→Form} (hf : FCode f) (hg : FCode g) : FCode (fun e=>Form.and (f e) (g e)) :=
  fNeg (fImp hf (fNeg hg))
def fEx (x : Nat) {f : Nat→Form} (hf : FCode f) : FCode (fun e=>Form.ex x (f e)) :=
  fNeg (fAll x (fNeg hf))
def fBAll (x : Nat) (t : TermCodeFamily) {f : Nat→Form} (hf : FCode f) : FCode (fun e=>Form.bAll x (t.term e) (f e)) :=
  fAll x (fImp (fLt (.const (.var x)) t) hf)
def fBEx (x : Nat) (t : TermCodeFamily) {f : Nat→Form} (hf : FCode f) : FCode (fun e=>Form.bEx x (t.term e) (f e)) :=
  fEx x (fAnd (fLt (.const (.var x)) t) hf)

def fQuantify (lo m : Nat) {f : Nat→Form} (hf : FCode f) : FCode (fun e=>quantify lo m (f e)) := by
  induction m generalizing lo with
  | zero => exact hf
  | succ m ih => exact fEx _ (ih _)

def fConjList {m : Nat} (fs : Fin m→Nat→Form) (h : ∀ i,FCode (fs i)) :
    FCode (fun e=>conjList (List.ofFn (fun i=>fs i e))) := by
  induction m with
  | zero => exact fConst _
  | succ m ih =>
    cases m with
    | zero => simpa [List.ofFn_succ,conjList] using h 0
    | succ m =>
      have ph := fAnd (h 0) (ih (fun i=>fs i.succ) (fun i=>h i.succ))
      simpa [List.ofFn_succ,conjList] using ph

def fBeta (b c i v : TermCodeFamily) : FCode (fun e=>betaForm (b.term e) (c.term e) (i.term e) (v.term e)) := by
  let one := TermCodeFamily.const (.num 1)
  let m := one.add ((i.add one).mul c)
  exact fAnd (fLt v m)
    (fBEx 11 b.succ (fEq b (((TermCodeFamily.const (.var 11)).mul m).add v)))

theorem fixedFlatMap {m : Nat} (ts : Fin m→TermCodeFamily) (e : Nat) :
    (List.ofFn (fun i=>(ts i).term e)).flatMap Term.vars =
    (List.ofFn (fun i=>(ts i).term 0)).flatMap Term.vars := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatMap_cons]
    rw [(ts 0).fixedVars e,ih (fun i=>ts i.succ)]

theorem fixedBound {m : Nat} (ts : Fin m→TermCodeFamily) (out : TermCodeFamily) (e : Nat) :
    bound (fun i=>(ts i).term e) (out.term e)=bound (fun i=>(ts i).term 0) (out.term 0) := by
  unfold bound
  rw [out.fixedVars e,fixedFlatMap ts e]

def compileFamily {m : Nat} : (r : PR m) → (ts : Fin m→TermCodeFamily) → (out : TermCodeFamily) →
    FCode (fun e=>compile r (fun i=>(ts i).term e) (out.term e))
  | .zero, ts, out => fEq (.const .zero) out
  | .succ, ts, out => fEq (ts 0).succ out
  | .proj i, ts, out => fEq (ts i) out
  | @PR.comp n m r rs, ts, out => by
    let lo := bound (fun i=>(ts i).term 0) (out.term 0)
    let zs : Fin m→TermCodeFamily := fun i=>.const (.var (lo+i.val))
    have hh := fQuantify lo m (fAnd (fConjList (fun i e=>compile (rs i) (fun j=>(ts j).term e) ((zs i).term e)) (fun i=>compileFamily (rs i) ts (zs i))) (compileFamily r zs out))
    apply hh.ofEq
    intro e
    dsimp [compile,compSyntax,zs,TermCodeFamily.const,lo]
    rw [fixedBound ts out e]
  | @PR.recN n base step, ts, out => by
    let lo := bound (fun i=>(ts i).term 0) (out.term 0)
    let B := lo+0
    let C := lo+1
    let I := lo+2
    let U := lo+3
    let V := lo+4
    let vb := TermCodeFamily.const (.var B)
    let vc := TermCodeFamily.const (.var C)
    let vi := TermCodeFamily.const (.var I)
    let vu := TermCodeFamily.const (.var U)
    let vv := TermCodeFamily.const (.var V)
    let rest : Fin n→TermCodeFamily := fun i=>ts i.succ
    let args : Fin (n+2)→TermCodeFamily := Fin.cases vu (Fin.cases vi rest)
    have pb := compileFamily base rest vu
    have ps := compileFamily step args vv
    have beta0 := fBeta vb vc (.const .zero) vu
    have betaI := fBeta vb vc vi vu
    have betaNext := fBeta vb vc vi.succ vv
    have ini := fEx U (fAnd beta0 pb)
    have mov := fBAll I (ts 0) (fEx U (fEx V (fAnd betaI (fAnd betaNext ps))))
    have las := fEx I (fEx U (fAnd (fEq vi (ts 0)) (fAnd betaI (fEq vu out))))
    have hh := fEx B (fEx C (fAnd ini (fAnd mov las)))
    apply hh.ofEq
    intro e
    have ea : (fun i => (args i).term e) =
        Fin.cases (.var U) (Fin.cases (.var I) (fun i => (ts i.succ).term e)) := by
      funext j
      refine Fin.cases rfl (fun k=>Fin.cases rfl (fun _=>rfl) k) j
    simp only [compile,recSyntax,fixedBound ts out e,ea]
    rfl



#print axioms compileFamily
end L2Logic.CodedOmega.Literal
