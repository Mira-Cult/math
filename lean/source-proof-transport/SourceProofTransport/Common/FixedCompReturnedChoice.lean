import GradedClocks.Internal.ApertureTierComprehension
import SourceProofTransport.Common.FixedInductionReturn

/-! The query fixes how many times one original Ind step runs. The
returned proof of one fixed disjunction is sent through one original
Real comprehension's certificate and then invokes one of two true
observers. The observer reads the delivered proof, not the query digit. -/
namespace Aperture.Tier.FixedCompReturnedChoice
open Z3Source
open Aperture.Pure.Oracle (E Data Dialogue Eval Run initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source (fn dual ty biT sty)
open Aperture.Tier.Source.Comprehension
open Aperture.Tier.Source.Tame (Check)

abbrev OEnv := Aperture.Pure.Oracle.Env
abbrev N := Ty.ground
def c : Ctx := .empty 2
def baseFm : Fm := .eqN .zero .zero
def A : Fm := .or baseFm baseFm
def theta := indFormula A
def chi := compFormula .nat A
abbrev Q := ty baseFm
abbrev P := ty A
abbrev Oracle := fn N N
abbrev Receiver := fn Q N
abbrev Step := fn N (fn P P)
abbrev Consumer := consumer .nat A
abbrev Pkg := fn Consumer N

def compLeaf : Pf := .comp .nat A
def indLeaf : Pf := .ind A
def leftLeaf : Pf := .orR1 baseFm (.eqRefl .nat (.num .zero))
def rightLeaf : Pf := .orR2 baseFm (.eqRefl .nat (.num .zero))

theorem exact_stock :
    infer c compLeaf = some ⟨[],[chi]⟩ ∧
    infer c indLeaf = some ⟨[],[theta]⟩ ∧
    infer c leftLeaf = some ⟨[],[A]⟩ ∧
    infer c rightLeaf = some ⟨[],[A]⟩ := by decide +kernel

def stProof := Source.stable Source.numeric (c.push .nat) A (by decide +kernel)
def compOffer : Source.Proof c [] [chi] :=
  issue (t := .nat) (by decide +kernel) stProof (fromStability c A)
def indOffer : Source.Proof c [] [theta] := Source.induction c A (by decide +kernel)

def injectLeft : E := .lam (.lam (.call 1 2))
def injectRight : E := .lam (.lam (.call 0 2))
def retRight : E := .lam (.lam (.ret 3))
def chooseLeft : E := .lam .zero
def chooseRight : E := .lam (.bind .zero (.succ 0))

/-- After in then out, the only discriminator invoked is Out's returned
proof at slot 0; the retained index isn't inspected in this continuation. -/
def observeChoice : E :=
  .bind chooseLeft (.bind (.call 1 0) (.bind chooseRight (.call 1 0)))

def pointBranch : E :=
  .bind (.call 0 6) (.bind (.call 2 0) observeChoice)

def point : E := .bind (.call 0 4) (.bind (.lam (.lam pointBranch)) (.call 1 0))
def handler : E := .lam (.lam (.lam point))
def after : E := .bind (.call 2 0) (.bind handler (.call 11 0))

def indClient : E :=
  .bind Source.yes (.bind injectLeft (.bind (.bind (.ret 1) injectRight)
    (.bind (.call 3 1) (.bind retRight (.bind (.call 1 0)
      (.bind .zero (.bind (.call 9 0) after)))))))

def cf : Source.Frame c := ((Source.Frame.start 2).push Oracle).push (dual chi)
def iF : Source.Frame c := (((Source.Frame.start 2).push Oracle).push Pkg).push (dual theta)

def ce : E := compOffer.term cf .nil (.add 0 rfl .nil)
def ie : E := indOffer.term iF .nil (.add 0 rfl .nil)
def packBody : E := give (t:=.nat) (by decide +kernel) stProof (fromStability c A) cf
def compClient : E := .bind (.lam indClient) ie
def program : E := .bind (.lam compClient) ce

theorem exact_entries :
    ce = .bind (.lam packBody) (.call 1 0) ∧ ie = .bind Source.inductionTerm (.call 1 0) := ⟨rfl,rfl⟩

def pointTyped (γ : List Ty) (α : Ty) :
    Check 0 (fn N (biT α P) :: fn N (fn N (fn Q (biT α α))) ::
      fn N (sty α) :: P :: N :: γ) point N :=
  .bind (.call (a := N) rfl rfl)
    (.bind (a := fn (fn α P) (fn (fn P α) N))
      (.lam (.lam
        (.bind (.call (a := P) rfl rfl)
          (.bind (.call (a := α) rfl rfl)
            (.bind (a := Receiver) (.lam .zero)
              (.bind (.call (a := Receiver) rfl rfl)
                (.bind (a := Receiver) (.lam (.bind .zero (.succ rfl)))
                  (.call (a := Receiver) rfl rfl))))))))
      (.call (a := fn (fn α P) (fn (fn P α) N)) rfl rfl))

def handlerTyped :
    Check 0 [P,N,N,fn N P,Step,fn Step (fn N P),P,P,Q,ty theta,Pkg,Oracle] handler Consumer :=
  .gen trivial (.lam (.lam (.lam (pointTyped _ _))))

def indClientTyped : Check 0 [Pkg,Oracle] (.lam indClient) (dual theta) :=
  .lam (.bind (Source.yesTyped _) (.bind (a := P) (.lam (.lam (.call (a := Q) rfl rfl)))
    (.bind (a := P) (.bind (.ret rfl) (.lam (.lam (.call (a := Q) rfl rfl))))
      (.bind (.call (a := P) rfl rfl)
        (.bind (a := Step) (.lam (.lam (.ret rfl))) (.bind (.call (a := Step) rfl rfl)
          (.bind .zero (.bind (.call (a := N) rfl rfl) (.bind (.call (a := N) rfl rfl)
            (.bind handlerTyped (.call (a := Consumer) rfl rfl)))))))))))

def typed : Check 0 [Oracle] program N :=
  .bind (.lam (.bind indClientTyped (indOffer.typed iF .nil (.add 0 rfl .nil))))
    (compOffer.typed cf .nil (.add 0 rfl .nil))

end Aperture.Tier.FixedCompReturnedChoice
