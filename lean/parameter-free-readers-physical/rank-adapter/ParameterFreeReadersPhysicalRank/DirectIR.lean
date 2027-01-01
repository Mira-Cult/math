import ParameterFreeReadersPhysical.Compiler
import ParameterFreeReadersPhysical.Typing
import ParameterFreeReadersPhysical.FactorInference
import ParameterFreeReadersPhysical.ModeInference
import ParameterFreeReadersPhysicalRank.DirectPureObservation

namespace ParameterFreeReaders.VeblenWitness.DirectIR
open ParameterFreeReaders.PhysicalPlacement Aperture.Graded.Port
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

abbrev CN : Form := Form.numeral
abbrev O : Form := .closed (X⇒(X⇒X)⇒((CN⇒X)⇒X)⇒X)
abbrev H : Form := O⇒O
abbrev Family : Form := CN⇒H

def fold (t z s l : IR) : IR := .spec t z.form@@z@@s@@l

/-- Same homogeneous indexed Church iterator as the direct pure
semantic term, with an explicit result interface. -/
def iterate (a : Form) : Build IR :=
  lamM CN fun n=>lamM a fun z=>lamM (CN⇒a⇒a) fun s=>do
    let step ← lamM (CN⇒a⇒a) fun k=>lamM CN fun i=>lamM a fun x=>do
      pure (k@@((←succN)@@i)@@(s@@i@@x))
    let base ← lamM CN fun _=>lamM a fun x=>pure x
    pure (.spec n (CN⇒a⇒a)@@step@@base@@(←numeral 0)@@z)

def predRaw : Build IR := lamM CN fun n=>do
  let step ← lamM Pair fun p=>do
    pure ((←pair)@@((←second)@@p)@@((←succN)@@((←second)@@p)))
  pure ((←first)@@(.spec n Pair@@step@@((←pair)@@(←numeral 0)@@(←numeral 0))))

def ifZeroRaw (a : Form) : Build IR := lamM CN fun n=>lamM a fun z=>lamM a fun s=>do
  let constant ← lamM a fun _=>pure s
  pure (.spec n a@@constant@@z)

def decodeRaw : Build IR := lamM CN fun n=>do
  let step ← lamM Pair fun p=>do
    let a := (←first)@@p
    let yes := (←pair)@@((←succN)@@((←second)@@p))@@(←numeral 0)
    let no := (←pair)@@((←predRaw)@@((←first)@@p))@@((←succN)@@((←second)@@p))
    pure ((←ifZeroRaw Pair)@@a@@yes@@no)
  pure ((←first)@@(.spec n Pair@@step@@((←pair)@@(←numeral 0)@@(←numeral 0))))

/-- The pure Church ordinal algebra, with direct ground-level fork
observation rather than a continuation translation. -/
def inputs : Build (IR×IR) := do
  let zBody ← lamM X fun z=>lamM (X⇒X) fun _=>lamM ((CN⇒X)⇒X) fun _=>pure z
  let zero := IR.gen false zBody
  let succ ← lamM O fun t=>do
    let body ← lamM X fun z=>lamM (X⇒X) fun s=>lamM ((CN⇒X)⇒X) fun l=>
      pure (s@@fold t z s l)
    pure (.gen false body)
  let lim ← lamM (CN⇒O) fun f=>do
    let body ← lamM X fun z=>lamM (X⇒X) fun s=>lamM ((CN⇒X)⇒X) fun l=>do
      let g ← lamM CN fun n=>pure (fold (f@@n) z s l)
      pure (l@@g)
    pure (.gen false body)
  let add ← lamM O fun a=>lamM O fun b=>pure (fold b a succ lim)
  let times ← lamM O fun a=>do
    let cb ← lamM CN fun n=>do
      let step ← lamM CN fun _=>lamM O fun x=>pure (add@@x@@a)
      pure ((←iterate O)@@n@@zero@@step)
    pure (lim@@cb)
  let exp ← lamM O fun a=>pure (fold a (succ@@zero) times lim)
  let common ← lamM Family fun h=>lamM O fun a=>do
    let cb ← lamM CN fun n=>do
      let step ← lamM CN fun i=>lamM O fun x=>do pure (succ@@(h@@((←decodeRaw)@@i)@@x))
      pure ((←iterate O)@@n@@(succ@@a)@@step)
    pure (lim@@cb)
  let enum ← lamM Family fun h=>lamM O fun a=>pure (fold a (common@@h@@zero) (common@@h) lim)
  let veblen ← lamM O fun a=>do
    let step ← lamM H fun h=>do
      let family ← lamM CN fun _=>pure h
      pure (enum@@family)
    pure (fold a exp step enum)
  let cb ← lamM CN fun n=>do
    let step ← lamM CN fun _=>lamM O fun a=>pure (veblen@@a@@zero)
    pure ((←iterate O)@@n@@(succ@@zero)@@step)
  let gamma := lim@@cb
  let os ← lamM .out fun t=>do pure (.port (←lamM CN fun _=>pure t))
  let ol ← lamM (CN⇒.out) fun f=>pure (.port f)
  let observe ← lamM O fun t=>pure (fold t .endMark os ol)
  pure (observe@@gamma,observe@@(succ@@gamma))

def gammaIR : IR := ((inputs.run 0).1).1
def gammaSuccIR : IR := ((inputs.run 0).1).2

open Aperture.Pure
def pureErase (names : List Nat) : IR→Option T
  | .var i _=>(findName i names).map T.var
  | .lam i _ t=>(pureErase (i::names) t).map T.lam
  | .gen _ t | .spec t _=>pureErase names t
  | .app f x=>do pure (.app (←pureErase names f) (←pureErase names x))
  | .port t=>(pureErase names t).map T.q
  | .endMark=>some .z
  | _=>none

theorem gammaPureExact : pureErase [] gammaIR=some DirectPure.gammaPure := rfl
theorem gammaSuccPureExact : pureErase [] gammaSuccIR=some DirectPure.gammaSuccPure := rfl

#print axioms gammaPureExact
#print axioms gammaSuccPureExact
end ParameterFreeReaders.VeblenWitness.DirectIR
