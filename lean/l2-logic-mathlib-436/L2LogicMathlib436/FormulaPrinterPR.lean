import L2LogicMathlib436.NumericSyntax
import PALogic.PRRepresentation

/-! Primitive-recursive code of the actual deterministic PR compiler
on a family of terms whose variable lists are fixed. In particular the
program number may be an arbitrarily large numeral. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge

abbrev FPrim (f : Nat→Form) := Primrec (fun e => formCode (L2Logic.L2.ofPA (f e)))
structure TermFamily where
  term : Nat→Term
  primitive : Primrec (fun e=>termCode (term e))
  fixedVars : ∀ e, (term e).vars=(term 0).vars

def TermFamily.const (t : Term) : TermFamily where
  term := fun _=>t
  primitive := Primrec.const _
  fixedVars := fun _=>rfl

def TermFamily.succ (t : TermFamily) : TermFamily where
  term := fun e=>.succ (t.term e)
  primitive := pair_prim.comp (Primrec.const 2) t.primitive
  fixedVars := t.fixedVars

def TermFamily.add (t u : TermFamily) : TermFamily where
  term := fun e=>.add (t.term e) (u.term e)
  primitive := pair_prim.comp (Primrec.const 3) (pair_prim.comp t.primitive u.primitive)
  fixedVars := fun e=>by simp [Term.vars,t.fixedVars e,u.fixedVars e]

def TermFamily.mul (t u : TermFamily) : TermFamily where
  term := fun e=>.mul (t.term e) (u.term e)
  primitive := pair_prim.comp (Primrec.const 4) (pair_prim.comp t.primitive u.primitive)
  fixedVars := fun e=>by simp [Term.vars,t.fixedVars e,u.fixedVars e]

theorem numeralCode_prim : Primrec (fun e=>termCode (Term.num e)) := by
  apply (Primrec.nat_rec₁ (termCode .zero) ((pair_prim.comp (Primrec.const 2) Primrec.snd).to₂)).of_eq
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>simp [Term.num,termCode,←ih]

def TermFamily.number : TermFamily where
  term := Term.num
  primitive := numeralCode_prim
  fixedVars := fun e=>by induction e <;> simp_all [Term.num,Term.vars]

theorem fEq (t u : TermFamily) : FPrim (fun e=>.eq (t.term e) (u.term e)) :=
  pair_prim.comp (Primrec.const 0) (pair_prim.comp t.primitive u.primitive)
theorem fLt (t u : TermFamily) : FPrim (fun e=>.lt (t.term e) (u.term e)) :=
  pair_prim.comp (Primrec.const 1) (pair_prim.comp t.primitive u.primitive)

theorem fImp {f g : Nat→Form} (hf : FPrim f) (hg : FPrim g) : FPrim (fun e=>.imp (f e) (g e)) :=
  pair_prim.comp (Primrec.const 3) (pair_prim.comp hf hg)
theorem fNeg {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>.neg (f e)) :=
  pair_prim.comp (Primrec.const 4) hf
theorem fAll (x : Nat) {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>.all x (f e)) :=
  pair_prim.comp (Primrec.const 5) (pair_prim.comp (Primrec.const x) hf)

theorem fAnd {f g : Nat→Form} (hf : FPrim f) (hg : FPrim g) : FPrim (fun e=>Form.and (f e) (g e)) :=
  fNeg (fImp hf (fNeg hg))
theorem fEx (x : Nat) {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>Form.ex x (f e)) :=
  fNeg (fAll x (fNeg hf))
theorem fBAll (x : Nat) (t : TermFamily) {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>Form.bAll x (t.term e) (f e)) :=
  fAll x (fImp (fLt (.const (.var x)) t) hf)
theorem fBEx (x : Nat) (t : TermFamily) {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>Form.bEx x (t.term e) (f e)) :=
  fEx x (fAnd (fLt (.const (.var x)) t) hf)

theorem fQuantify (lo m : Nat) {f : Nat→Form} (hf : FPrim f) : FPrim (fun e=>quantify lo m (f e)) := by
  induction m generalizing lo with
  | zero => exact hf
  | succ m ih => exact fEx _ (ih _)

theorem fConjList {m : Nat} (fs : Fin m→Nat→Form) (h : ∀ i,FPrim (fs i)) :
    FPrim (fun e=>conjList (List.ofFn (fun i=>fs i e))) := by
  induction m with
  | zero => exact Primrec.const _
  | succ m ih =>
    cases m with
    | zero => simpa [List.ofFn_succ,conjList] using h 0
    | succ m =>
      have ph := fAnd (h 0) (ih (fun i=>fs i.succ) (fun i=>h i.succ))
      simpa [List.ofFn_succ,conjList] using ph

theorem fBeta (b c i v : TermFamily) : FPrim (fun e=>betaForm (b.term e) (c.term e) (i.term e) (v.term e)) := by
  let one := TermFamily.const (.num 1)
  let m := one.add ((i.add one).mul c)
  exact fAnd (fLt v m)
    (fBEx 11 b.succ (fEq b (((TermFamily.const (.var 11)).mul m).add v)))

theorem fixedFlatMap {m : Nat} (ts : Fin m→TermFamily) (e : Nat) :
    (List.ofFn (fun i=>(ts i).term e)).flatMap Term.vars =
    (List.ofFn (fun i=>(ts i).term 0)).flatMap Term.vars := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.ofFn_succ,List.flatMap_cons]
    rw [(ts 0).fixedVars e,ih (fun i=>ts i.succ)]

theorem fixedBound {m : Nat} (ts : Fin m→TermFamily) (out : TermFamily) (e : Nat) :
    bound (fun i=>(ts i).term e) (out.term e)=bound (fun i=>(ts i).term 0) (out.term 0) := by
  unfold bound
  rw [out.fixedVars e,fixedFlatMap ts e]

theorem compileFamily {m : Nat} (r : PR m) :
    ∀ (ts : Fin m→TermFamily) (out : TermFamily), FPrim
      (fun e=>compile r (fun i=>(ts i).term e) (out.term e)) := by
  induction r with
  | zero => intro ts out; exact fEq (.const .zero) out
  | succ => intro ts out; exact fEq (ts 0).succ out
  | proj i => intro ts out; exact fEq (ts i) out
  | @comp n m r rs hr hrs =>
    intro ts out
    let lo := bound (fun i=>(ts i).term 0) (out.term 0)
    let zs : Fin m→TermFamily := fun i=>.const (.var (lo+i.val))
    have hh := fQuantify lo m (fAnd (fConjList (fun i e=>compile (rs i) (fun j=>(ts j).term e) ((zs i).term e)) (fun i=>hrs i ts (zs i))) (hr zs out))
    apply hh.of_eq
    intro e
    dsimp [compile,compSyntax,zs,TermFamily.const,lo]
    rw [fixedBound ts out e]
  | @recN n base step hb hs =>
    intro ts out
    let lo := bound (fun i=>(ts i).term 0) (out.term 0)
    let B := lo+0
    let C := lo+1
    let I := lo+2
    let U := lo+3
    let V := lo+4
    let vb := TermFamily.const (.var B)
    let vc := TermFamily.const (.var C)
    let vi := TermFamily.const (.var I)
    let vu := TermFamily.const (.var U)
    let vv := TermFamily.const (.var V)
    let rest : Fin n→TermFamily := fun i=>ts i.succ
    let args : Fin (n+2)→TermFamily := Fin.cases vu (Fin.cases vi rest)
    have pb := hb rest vu
    have ps := hs args vv
    have beta0 := fBeta vb vc (.const .zero) vu
    have betaI := fBeta vb vc vi vu
    have betaNext := fBeta vb vc vi.succ vv
    have ini := fEx U (fAnd beta0 pb)
    have mov := fBAll I (ts 0) (fEx U (fEx V (fAnd betaI (fAnd betaNext ps))))
    have las := fEx I (fEx U (fAnd (fEq vi (ts 0)) (fAnd betaI (fEq vu out))))
    have hh := fEx B (fEx C (fAnd ini (fAnd mov las)))
    apply hh.of_eq
    intro e
    have ea : (fun i => (args i).term e) =
        Fin.cases (.var U) (Fin.cases (.var I) (fun i => (ts i.succ).term e)) := by
      funext j
      refine Fin.cases rfl (fun k=>Fin.cases rfl (fun _=>rfl) k) j
    simp only [compile,recSyntax,fixedBound ts out e,ea]
    rfl

#print axioms numeralCode_prim
#print axioms compileFamily
end L2Logic.CodedOmega
