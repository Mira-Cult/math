import GradedClocks.Internal.ApertureTierComprehension
import SourceProofTransport.Common.FixedInductionReturn

/-! At one fixed reply-selected Ind site, re-enter one originally compiled
Real comprehension package. The selected method calls themselves occur in
the exact E evaluation evidence below; no Native/Raw trace is inferred. -/
namespace Aperture.Tier.FixedInductionCapturedComp
open Z3Source
open Aperture.Pure.Oracle (E Data Dialogue Eval Has initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source (fn jt dual ty andT biT sty stT gdT)
open Aperture.Tier.Source.Comprehension
open Aperture.Tier.Source.Tame (Check)

abbrev OEnv := Aperture.Pure.Oracle.Env
abbrev Ground := Ty.ground
def c : Ctx := Ctx.empty 2
def A : Fm := .eqN .zero .zero
def theta := indFormula A
def realExist := compFormula .nat A
def compStock : Pf := .comp .nat A
def indStock : Pf := .ind A
theorem exact_stock :
    infer c compStock = some ⟨[],[realExist]⟩ ∧
    infer c indStock = some ⟨[],[theta]⟩ := ⟨by decide +kernel,by decide +kernel⟩

abbrev P := ty A
abbrev IndexFn := fn Ground Ground
abbrev StepT := fn Ground (fn P P)
abbrev Consumer := consumer .nat A
abbrev Pkg := fn Consumer Ground
abbrev Fwd (a : Ty) := fn a P
abbrev Rev (a : Ty) := fn P a

def compOffer : Source.Proof c [] [realExist] :=
  issue (t := .nat) (by decide +kernel)
    (Source.stable Source.numeric (c.push .nat) A (by decide +kernel))
    (fromStability c A)
def indOffer : Source.Proof c [] [theta] :=
  Source.induction c A (by decide +kernel)

-- The first pair field runs Out; the second runs In. Under their
-- two own application binders, call In with the actual old Eq, then
-- call Out with that exact returned abstract member.
def pointBody : E :=
  .bind (.call 0 10) (.bind (.call 2 0)
    (.bind (.lam (.ret 14)) (.call 1 0)))

-- Entry [cert,gd,st,old,i,part,base,ind,pkg,oracle].
-- Use actual st i, gd i i old, cert i; then run its actual In/Out pair.
def point : E :=
  .bind (.call 2 4) (.bind (.call 2 5) (.bind (.call 0 6)
    (.bind (.call 0 6) (.bind (.call 4 8)
      (.bind (.lam (.lam pointBody)) (.call 1 0))))))

def pointHandler : E := .lam (.lam (.lam point))
def stepBody : E := .bind pointHandler (.bind (.call 6 0) (.ret 2))
def step : E := .lam (.lam stepBody)

def finish : E := .bind (.lam (.ret 0)) (.call 1 0)
def afterReply : E := .bind (.call 2 0) finish
def indClient : E :=
  .bind Source.yes (.bind (.call 1 0)
    (.bind step (.bind (.call 1 0)
      (.bind .zero (.bind (.call 7 0) afterReply)))))

def compFrame : Source.Frame c :=
  ((Source.Frame.start 2).push IndexFn).push (dual realExist)
def compSite : Source.Ports compFrame.types dual [realExist] := .add 0 rfl .nil
def compEntry : E := compOffer.term compFrame .nil compSite
def compBody : E :=
  give (t := .nat) (by decide +kernel)
    (Source.stable Source.numeric (c.push .nat) A (by decide +kernel))
    (fromStability c A) compFrame

theorem exact_comp_entry : compEntry = .bind (.lam compBody) (.call 1 0) := rfl

def indFrame : Source.Frame c :=
  (((Source.Frame.start 2).push IndexFn).push Pkg).push (dual theta)
def indSite : Source.Ports indFrame.types dual [theta] := .add 0 rfl .nil
def indEntry : E := indOffer.term indFrame .nil indSite
theorem exact_ind_entry :
    indEntry = .bind Source.inductionTerm (.call 1 0) := rfl

def compClient : E := .bind (.lam indClient) indEntry
def originalRun : E := .bind (.lam compClient) compEntry

def pointTyped (γ : List Ty) (a : Ty) :
    Check 0 (fn Ground (biT a P) :: fn Ground (fn Ground (fn P (biT a a))) ::
      fn Ground (sty a) :: P :: Ground :: γ) point Ground :=
  .bind (.call (a := Ground) rfl rfl)
    (.bind (.call (a := Ground) rfl rfl)
      (.bind (.call (a := Ground) rfl rfl)
        (.bind (.call (a := P) rfl rfl)
          (.bind (.call (a := Ground) rfl rfl)
            (.bind (a := fn (Fwd a) (fn (Rev a) Ground))
              (.lam (.lam (.bind (.call (a := P) rfl rfl)
                (.bind (.call (a := a) rfl rfl)
                  (.bind (.lam (.ret rfl)) (.call (a := IndexFn) rfl rfl))))))
              (.call (a := fn (Fwd a) (fn (Rev a) Ground)) rfl rfl))))))

def handlerTyped : Check 0 [P,Ground,fn StepT (fn Ground P),P,ty theta,Pkg,IndexFn]
    pointHandler Consumer :=
  .gen trivial (.lam (.lam (.lam (pointTyped _ _))))

def stepTyped : Check 0 [fn StepT (fn Ground P),P,ty theta,Pkg,IndexFn] step StepT :=
  .lam (.lam (.bind handlerTyped
    (.bind (.call (a := Consumer) rfl rfl) (.ret rfl))))

def indClientTyped : Check 0 [Pkg,IndexFn] (.lam indClient) (dual theta) :=
  .lam (.bind (Source.yesTyped _) (.bind (.call (a := P) rfl rfl)
    (.bind stepTyped (.bind (.call (a := StepT) rfl rfl)
      (.bind .zero (.bind (.call (a := Ground) rfl rfl)
        (.bind (.call (a := Ground) rfl rfl)
          (.bind (.lam (.ret rfl)) (.call (a := IndexFn) rfl rfl)))))))))

def compClientTyped : Check 0 [IndexFn] (.lam compClient) (dual realExist) :=
  .lam (.bind indClientTyped (indOffer.typed indFrame .nil indSite))

def originalTyped : Check 0 [IndexFn] originalRun Ground :=
  .bind compClientTyped (compOffer.typed compFrame .nil compSite)

end Aperture.Tier.FixedInductionCapturedComp
