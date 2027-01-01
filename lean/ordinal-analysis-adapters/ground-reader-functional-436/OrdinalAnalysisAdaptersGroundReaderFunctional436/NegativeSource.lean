import OrdinalAnalysisAdaptersGroundReaderFunctional436.NegativeDerivation
import L2Logic.RCA0Certificate
/-! Literal logical normalization of every accepted RCA0/WKL0 proof
certificate. The output is constructive natural-deduction proof
syntax, not a proposition of derivability. Only actual source
arithmetic/induction, Delta1 comprehension and WKL remain as typed
nonlogical obligations. No theorem enumeration or semantic proof
choice is performed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Negative
open L2Logic L2Logic.L2
open L2Logic.ACA0 (AxCertificate Certificate)
open PALogic.Spec.PA (Term)

inductive ArithmeticLeaf : AxCertificate→Prop where
  | pa1 (t : Term) : ArithmeticLeaf (.pa1 t)
  | pa2 (t u : Term) : ArithmeticLeaf (.pa2 t u)
  | pa3 (t : Term) : ArithmeticLeaf (.pa3 t)
  | pa4 (t u : Term) : ArithmeticLeaf (.pa4 t u)
  | pa5 (t : Term) : ArithmeticLeaf (.pa5 t)
  | pa6 (t u : Term) : ArithmeticLeaf (.pa6 t u)
  | ltZero (t : Term) : ArithmeticLeaf (.ltZero t)
  | ltSucc (t u : Term) : ArithmeticLeaf (.ltSucc t u)
  | ind (x : Nat) (p : Form) : ArithmeticLeaf (.ind x p)

inductive Obligation (wkl : Bool) : Form→Type where
  | arithmetic (a : AxCertificate) : ArithmeticLeaf a → a.Valid →
      RCA0.Allowed a → Obligation wkl a.conclusion
  | extra (p : Form) : RCA0.Extra wkl p → Obligation wkl p

def logical (wkl : Bool) (a : AxCertificate) (v : a.Valid)
    (allowed : RCA0.Allowed a) : ND (Obligation wkl) [] a.conclusion :=
  match a with
  | .k1 p q=>by
    exact .impI (.impI (.hypothesis (by simp)))
  | .k2 p q r=>by
    apply ND.impI
    apply ND.impI
    apply ND.impI
    exact ND.impE (p:=q) (ND.impE (p:=p) (ND.hypothesis (by simp))
      (ND.hypothesis (by simp))) (ND.impE (p:=p) (ND.hypothesis (by simp)) (ND.hypothesis (by simp)))
  | .k3 p q=>by
    apply ND.impI
    apply ND.impI
    apply ND.impE (stable q).closed
    apply ND.negI
    exact ND.negE (p:=p) (ND.impE (p:=.neg q) (ND.hypothesis (by simp))
      (ND.hypothesis (by simp))) (ND.hypothesis (by simp))
  | .all0Dist x p q=>by
    apply ND.impI
    apply ND.impI
    apply ND.all0I
    · intro f h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [Form.freeNumVars]
    · exact ND.impE (p:=p) (ND.all0Self (x:=x) (ND.hypothesis (by simp)))
        (ND.all0Self (x:=x) (ND.hypothesis (by simp)))
  | .all0Vacuous x p=>by
    apply ND.impI
    apply ND.all0I
    · intro q h
      have e:=List.mem_singleton.mp h
      subst q
      exact v
    · exact .hypothesis (by simp)
  | .all0Elim x t p=>.impI (.all0E t v (.hypothesis (by simp)))
  | .all1Dist X p q=>by
    apply ND.impI
    apply ND.impI
    apply ND.all1I
    · intro f h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [Form.freeSetVars]
    · exact ND.impE (p:=p) (ND.all1Self (X:=X) (ND.hypothesis (by simp)))
        (ND.all1Self (X:=X) (ND.hypothesis (by simp)))
  | .all1Vacuous X p=>by
    apply ND.impI
    apply ND.all1I
    · intro q h
      have e:=List.mem_singleton.mp h
      subst q
      exact v
    · exact .hypothesis (by simp)
  | .all1Elim X Y p=>.impI (.all1E Y v (.hypothesis (by simp)))
  | .eqRefl t=>.eqRefl t
  | .eqSubst x t u p=>.impI (.impI (.eqSubst v.1 v.2
      (.hypothesis (by simp)) (.hypothesis (by simp))))
  | .pa1 t=>.leaf (.arithmetic _ (.pa1 t) v allowed)
  | .pa2 t u=>.leaf (.arithmetic _ (.pa2 t u) v allowed)
  | .pa3 t=>.leaf (.arithmetic _ (.pa3 t) v allowed)
  | .pa4 t u=>.leaf (.arithmetic _ (.pa4 t u) v allowed)
  | .pa5 t=>.leaf (.arithmetic _ (.pa5 t) v allowed)
  | .pa6 t u=>.leaf (.arithmetic _ (.pa6 t u) v allowed)
  | .ltZero t=>.leaf (.arithmetic _ (.ltZero t) v allowed)
  | .ltSucc t u=>.leaf (.arithmetic _ (.ltSucc t u) v allowed)
  | .ind x p=>.leaf (.arithmetic _ (.ind x p) v allowed)
  | .arithComp _ _ _=>False.elim allowed

def translate (wkl : Bool) (c : Certificate) (h : RCA0.Restricted c)
    (v : c.Valid (RCA0.Extra wkl)) : ND (Obligation wkl) [] c.conclusion :=
  match c with
  | .ax a=>logical wkl a v h
  | .extra p=>.leaf (.extra p v)
  | .mp p q a b=>by
    have ma:=translate wkl a h.1 v.1.1.1
    have mb:=translate wkl b h.2 v.1.1.2
    exact .impE (v.1.2 ▸ ma) (v.2 ▸ mb)
  | .gen0 x p a=>by
    exact .all0I (fun _ q=>False.elim (List.not_mem_nil q)) (v.2 ▸ translate wkl a h v.1)
  | .gen1 X p a=>by
    exact .all1I (fun _ q=>False.elim (List.not_mem_nil q)) (v.2 ▸ translate wkl a h v.1)

def checked (wkl : Bool) (c : Certificate) (p : Form)
    (h : RCA0.check wkl c p=true) : ND (Obligation wkl) [] p :=
  let a:=(RCA0.checkExact wkl c p).mp h
  a.2.2 ▸ translate wkl c a.1 a.2.1

#print axioms logical
#print axioms translate
#print axioms checked
end Ground.Negative
