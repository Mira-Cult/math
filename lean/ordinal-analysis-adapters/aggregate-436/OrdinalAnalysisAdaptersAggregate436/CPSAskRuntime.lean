import OrdinalAnalysisAdaptersAggregate436.Addresses
import OrdinalAnalysisAdaptersAggregate436.SignatureSemantics
import OrderCPSBuilders
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation OrderCPS

theorem Admits.forward {v w : Value} {a : Address} (h : Admits v a)
    (r : RenVal v w) : Admits w a := by
  induction h generalizing w with
  | one => cases r; exact .one
  | left h ih =>
    cases r with
    | refl => exact .left h
    | add ra rb => exact .left (ih ra)
  | right h ih =>
    cases r with
    | refl => exact .right h
    | add ra rb => exact .right (ih rb)
  | product h g ih ig =>
    cases r with
    | refl => exact .product h g
    | product ra rb => exact .product (ih rb) (ig ra)
  | exponent h hs ih =>
    cases r with
    | refl => exact .exponent h hs
    | exp r => exact .exponent (fun x hx=>ih x hx r) hs
  | indexed hv ha ih =>
    cases r with
    | refl => exact .indexed hv ha
    | indexed r =>
      obtain ⟨w,hw,rw⟩ := hv.forward (.app r (.refl _))
      exact .indexed hw (ih rw)

theorem Admits.backward {v w : Value} {a : Address} (h : Admits v a)
    (r : RenVal w v) : Admits w a := by
  induction h generalizing w with
  | one => cases r; exact .one
  | left h ih =>
    cases r with
    | refl => exact .left h
    | add ra rb => exact .left (ih ra)
  | right h ih =>
    cases r with
    | refl => exact .right h
    | add ra rb => exact .right (ih rb)
  | product h g ih ig =>
    cases r with
    | refl => exact .product h g
    | product ra rb => exact .product (ih rb) (ig ra)
  | exponent h hs ih =>
    cases r with
    | refl => exact .exponent h hs
    | exp r => exact .exponent (fun x hx=>ih x hx r) hs
  | indexed hv ha ih =>
    cases r with
    | refl => exact .indexed hv ha
    | indexed r =>
      obtain ⟨w,hw,rw⟩ := hv.backward (.app r (.refl _))
      exact .indexed hw (ih rw)

theorem evalAfterPrefix {t : Term} {e : List Value} {v : Value}
    (h : Eval t e v) (p : List Value) :
    ∃ w, Eval (t.ren (·+p.length)) (p++e) w ∧ RenVal v w := by
  have hr : (fun i=>i+p.length) = (fun i=>p.length+i) := by funext i; omega
  exact h.forward (.eval (.ren _ _) (hr.symm ▸ appendShift p e))

theorem oneAfterPrefix {t : Term} {e : List Value} (h : Eval t e .one)
    (p : List Value) : Eval (t.ren (·+p.length)) (p++e) .one := by
  obtain ⟨v,hv,hr⟩ := evalAfterPrefix h p
  cases hr
  exact hv

theorem plusAfterPrefix {t : Term} {e : List Value} (h : Eval t e .plus)
    (p : List Value) : Eval (t.ren (·+p.length)) (p++e) .plus := by
  obtain ⟨v,hv,hr⟩ := evalAfterPrefix h p
  cases hr
  exact hv

theorem sumAfterPrefix {t : Term} {e : List Value} (h : Eval t e .sum)
    (p : List Value) : Eval (t.ren (·+p.length)) (p++e) .sum := by
  obtain ⟨v,hv,hr⟩ := evalAfterPrefix h p
  cases hr
  exact hv

/-- The exact body of the indexed child function in the source
query continuation. The argument is an ordinary Church numeral. -/
def cpsBranch (R : Ty) : Term :=
  .app (.app (.var 1) (numeralValue R (.var 0))) (.var 2)

def cpsAskBody (R : Ty) (one plus sum : Term) : Term :=
  .app (.app (plus.ren (·+2))
    (.app (sum.ren (·+2)) (.lam CN (cpsBranch R)))) (one.ren (·+2))

def cpsAskContinuation (R : Ty) (one plus sum : Term) (e : List Value) (k : Value) : Value :=
  .closure (cpsAskBody R one plus sum) (k::e)

def cpsBranchValue (R : Ty) (e : List Value) (h k : Value) : Value :=
  .closure (cpsBranch R) (h::k::e)

def cpsNumeralValue (R : Ty) (n : Nat) (e : List Value) : Value :=
  match numeralValue R (.var 0) with
  | .gen _ b => .poly b (numeral n::e)
  | _ => .zero

theorem cpsNumeralEval (R : Ty) (n : Nat) (e : List Value) :
    Eval (numeralValue R (.var 0)) (numeral n::e) (cpsNumeralValue R n e) :=
  .gen _ _ _

theorem cpsAskRun {R : Ty} {one plus sum : Term} {e : List Value}
    (hOne : Eval one e .one) (hPlus : Eval plus e .plus) (hSum : Eval sum e .sum)
    (h k : Value) :
    Apply (cpsAskContinuation R one plus sum e k) h
      (.add (.indexed (cpsBranchValue R e h k)) .one) :=
  .closure (.app (.app (plusAfterPrefix hPlus [h,k])
    (.app (sumAfterPrefix hSum [h,k]) (.lam _ _ _) (.sum _)) (.plus _))
    (oneAfterPrefix hOne [h,k]) (.plusLeft _ _))

theorem cpsAskClosureEval (R A : Ty) (f one plus sum : Term) (e : List Value) :
    Eval (askComp R A f one plus sum) e
      (.closure (.app (f.ren (·+1)) (.lam (.arr (V R CN) (C R A)) (cpsAskBody R one plus sum))) e) :=
  .lam _ _ _

theorem cpsAskClosureApply {R A : Ty} {f one plus sum : Term} {e : List Value} {k c z : Value}
    (hc : Eval (f.ren (·+1)) (k::e) c)
    (hz : Apply c (cpsAskContinuation R one plus sum e k) z) :
    Apply (.closure (.app (f.ren (·+1)) (.lam (.arr (V R CN) (C R A)) (cpsAskBody R one plus sum))) e) k z :=
  .closure (.app hc (.lam _ _ _) hz)

theorem cpsBranchRun {R : Ty} {e : List Value} {h k f r : Value} {n : Nat}
    (hf : Apply h (cpsNumeralValue R n (h::k::e)) f) (hr : Apply f k r) :
    Apply (cpsBranchValue R e h k) (numeral n) r :=
  .closure (.app (.app (.var rfl) (cpsNumeralEval R n _) hf) (.var rfl) hr)

theorem cpsRootMarker (R : Ty) (e : List Value) (h k : Value) :
    Admits (.add (.indexed (cpsBranchValue R e h k)) .one) (.right .unit) :=
  .right .one

theorem cpsChildAddress {R : Ty} {e : List Value} {h k f r : Value} {n : Nat} {a : Address}
    (hf : Apply h (cpsNumeralValue R n (h::k::e)) f) (hr : Apply f k r)
    (ha : Admits r a) :
    Admits (.add (.indexed (cpsBranchValue R e h k)) .one) (.left (.indexed n a)) :=
  .left (.indexed (cpsBranchRun hf hr) ha)

theorem childBeforeRoot (n : Nat) (a : Address) :
    Address.before (.left (.indexed n a)) (.right .unit)=true := by
  simp [Address.before]

theorem childBeforeChild (n m : Nat) (a b : Address) :
    Address.before (.left (.indexed n a)) (.left (.indexed m b))=true ↔
      n<m ∨ n=m ∧ Address.before a b=true := by
  simp [Address.before]

#print axioms cpsAskRun
#print axioms cpsBranchRun
#print axioms cpsChildAddress
#print axioms childBeforeChild
#print axioms Admits.forward
#print axioms Admits.backward
end NativeLongAsk.OrderSemantic