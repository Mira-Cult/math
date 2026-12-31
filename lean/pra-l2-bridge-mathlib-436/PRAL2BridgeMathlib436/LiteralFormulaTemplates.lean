import PRAL2BridgeMathlib436.LiteralTermTemplates

/-! Composition of the actual raw formula-printer templates. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
open L2Logic.L2 (ofPA)

def FormulaTemplate {f : Nat→Form} (c : FCode f) (p : Form) := ∀ (M : Type) [Ops M] [Model M],∀ n : M,
  at1 c.program n=subFormM true (lit 2) (numeralM n) (lit (formCode (ofPA p)))

theorem templateEq (t u : TermTemplate) :
    FormulaTemplate (fEq t.family u.family) (.eq t.template u.template) := by
  intro M _ _ n
  change at1 (tagPair 0 t.family.program u.family.program) n=_
  rw [at1,tagPair,pairE,pairE,constE]
  change codeTwoM 0 (at1 t.family.program n) (at1 u.family.program n)=
    subFormM true (lit 2) (numeralM n) (lit (formCode (.eq t.template u.template)))
  rw [formCode,litCodeTwo,subFormAtomic true 0 (Or.inl rfl)]
  exact congrArg₂ (codeTwoM 0) (t.read M n) (u.read M n)

theorem templateLt (t u : TermTemplate) :
    FormulaTemplate (fLt t.family u.family) (.lt t.template u.template) := by
  intro M _ _ n
  change at1 (tagPair 1 t.family.program u.family.program) n=_
  rw [at1,tagPair,pairE,pairE,constE]
  change codeTwoM 1 (at1 t.family.program n) (at1 u.family.program n)=
    subFormM true (lit 2) (numeralM n) (lit (formCode (.lt t.template u.template)))
  rw [formCode,litCodeTwo,subFormAtomic true 1 (Or.inr rfl)]
  exact congrArg₂ (codeTwoM 1) (t.read M n) (u.read M n)

theorem templateImp {f g : Nat→Form} {cf : FCode f} {cg : FCode g} {p q : Form}
    (hf:FormulaTemplate cf p) (hg:FormulaTemplate cg q) : FormulaTemplate (fImp cf cg) (.imp p q) := by
  intro M _ _ n
  change at1 (tagPair 3 cf.program cg.program) n=_
  rw [at1,tagPair,pairE,pairE,constE]
  change codeTwoM 3 (at1 cf.program n) (at1 cg.program n)=
    subFormM true (lit 2) (numeralM n) (lit (formCode (.imp (ofPA p) (ofPA q))))
  rw [formCode,litCodeTwo,subFormImp]
  exact congrArg₂ (codeTwoM 3) (hf M n) (hg M n)

theorem templateNeg {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fNeg cf) (.neg p) := by
  intro M _ _ n
  change at1 (tagOne 4 cf.program) n=_
  rw [at1,tagOne,pairE,constE]
  change codeOneM 4 (at1 cf.program n)=subFormM true (lit 2) (numeralM n) (lit (formCode (.neg (ofPA p))))
  rw [formCode,litCodeOne,subFormNeg]
  exact congrArg (codeOneM 4) (hf M n)

theorem templateAll (x : Nat) (ne:x≠2) {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fAll x cf) (.all x p) := by
  intro M _ _ n
  change at1 (tagPair 5 (constant x) cf.program) n=_
  rw [at1,tagPair,pairE,pairE,constE,constE]
  change codeTwoM 5 (lit x) (at1 cf.program n)=
    subFormM true (lit 2) (numeralM n) (lit (formCode (.all0 x (ofPA p))))
  rw [formCode,litCodeTwo,subFormAll true 5 (Or.inl rfl)]
  have e:¬((true=true∧(5:Nat)=5∨true=false∧5=6)∧(lit x:M)=lit 2):=
    fun h=>ne (litInjective _ _ h.2)
  rw [ite_eq_right e]
  exact congrArg (codeTwoM 5 (lit x)) (hf M n)

theorem templateAnd {f g : Nat→Form} {cf : FCode f} {cg : FCode g} {p q : Form}
    (hf:FormulaTemplate cf p) (hg:FormulaTemplate cg q) : FormulaTemplate (fAnd cf cg) (Form.and p q) :=
  templateNeg (templateImp hf (templateNeg hg))

theorem templateEx (x : Nat) (ne:x≠2) {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fEx x cf) (Form.ex x p) :=
  templateNeg (templateAll x ne (templateNeg hf))

theorem templateBAll (x : Nat) (ne:x≠2) (t : TermTemplate) {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fBAll x t.family cf) (Form.bAll x t.template p) :=
  templateAll x ne (templateImp (templateLt (.const (.var x) (by simpa [PALogic.Spec.PA.Term.vars] using Ne.symm ne)) t) hf)

theorem templateBEx (x : Nat) (ne:x≠2) (t : TermTemplate) {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fBEx x t.family cf) (Form.bEx x t.template p) :=
  templateEx x ne (templateAnd (templateLt (.const (.var x) (by simpa [PALogic.Spec.PA.Term.vars] using Ne.symm ne)) t) hf)

theorem templateQuantify (lo m : Nat) (hlo:2<lo) {f : Nat→Form} {cf : FCode f} {p : Form}
    (hf:FormulaTemplate cf p) : FormulaTemplate (fQuantify lo m cf) (quantify lo m p) := by
  induction m generalizing lo with
  | zero=>exact hf
  | succ m ih=>exact templateEx lo (by omega) (ih (lo+1) (by omega))

theorem templateTop : FormulaTemplate (fConst Form.top) Form.top := by
  intro M _ _ n
  rw [fConst,at1,constE]
  change lit (formCode (.eq PALogic.Spec.PA.Term.zero .zero))=
    subFormM true (lit 2) (numeralM n) (lit (formCode (.eq PALogic.Spec.PA.Term.zero .zero)))
  rw [formCode,litCodeTwo,subFormAtomic true 0 (Or.inl rfl)]
  rw [fixedTermSubNoVar _ 2 _ (by decide)]
  simp

theorem castProgram {f g : Nat→Form} (h : FCode f=FCode g) (fg:f=g) (c:FCode f) :
    (cast h c).program=c.program := by
  subst g
  have he:h=rfl:=Subsingleton.elim _ _
  rw [he]
  rfl

theorem templateConjList {m : Nat} (fs : Fin m→Nat→Form) (ps : Fin m→Form)
    (cs : ∀ i,FCode (fs i)) (h : ∀ i,FormulaTemplate (cs i) (ps i)) :
    FormulaTemplate (fConjList fs cs) (conjList (List.ofFn ps)) := by
  induction m with
  | zero=>exact templateTop
  | succ m ih=>
    cases m with
    | zero=>
      intro M _ _ n
      have ef : fs (0 : Fin 1)=(fun e=>conjList (List.ofFn (fun i=>fs i e))):=by funext e;simp [conjList,List.ofFn_succ]
      change at1 ((cast (congrArg FCode ef) (cs (0 : Fin 1))) : FCode (fun e=>conjList (List.ofFn (fun i=>fs i e)))).program n=_
      rw [castProgram _ ef]
      simpa [conjList,List.ofFn_succ] using h (0 : Fin 1) M n
    | succ m=>
      let e:=fAnd (cs 0) (fConjList (fun i=>fs i.succ) (fun i=>cs i.succ))
      intro M _ _ n
      let mid := fun a=>Form.and (fs 0 a) (conjList (fs 1 a :: List.ofFn (fun i=>fs i.succ.succ a)))
      have ef1:(fun a=>Form.and (fs 0 a) (conjList (List.ofFn (fun i=>fs i.succ a))))=mid:=by
        funext a;simp [mid,List.ofFn_succ]
      have ef2:mid=(fun a=>conjList (List.ofFn (fun i=>fs i a))):=by
        funext a;simp [mid,List.ofFn_succ,conjList]
      change at1 ((cast (congrArg FCode ef2) (cast (congrArg FCode ef1) e : FCode mid)) : FCode (fun a=>conjList (List.ofFn (fun i=>fs i a)))).program n=_
      rw [castProgram _ ef2,castProgram _ ef1]
      have t:=templateAnd (h 0) (ih (fun i=>fs i.succ) (fun i=>ps i.succ) (fun i=>cs i.succ) (fun i=>h i.succ))
      simpa [e,conjList,List.ofFn_succ] using t M n

theorem templateBeta (b c i v : TermTemplate) :
    FormulaTemplate (fBeta b.family c.family i.family v.family) (betaForm b.template c.template i.template v.template) := by
  let o:=TermTemplate.const (.num 1) (by decide)
  let m:=o.add ((i.add o).mul c)
  exact templateAnd (templateLt v m)
    (templateBEx 11 (by decide) b.succ (templateEq b (((TermTemplate.const (.var 11) (by decide)).mul m).add v)))

#print axioms templateAll
#print axioms templateConjList
#print axioms templateBeta
end L2Logic.CodedOmega.Literal
