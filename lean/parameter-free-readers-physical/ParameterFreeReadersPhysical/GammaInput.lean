import ParameterFreeReadersPhysical.Compiler

namespace PhysicalGammaReadable
open Aperture.Graded.Port ParameterFreeReaders ParameterFreeReaders.PhysicalPlacement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

abbrev O : Form := .closed (X⇒(X⇒X)⇒((N⇒X)⇒X)⇒X)
abbrev H : Form := O⇒O
abbrev Family : Form := N⇒H
abbrev Susp : Form := N⇒N

def foldIR (t z s l : IR) : IR := .spec t z.form@@z@@s@@l

/-- The same closed source definitions as the intrinsic reader
witness. Named hygienic binders are retained until the erasure proof;
there is no generated large table of source terms. -/
def inputs : Build (IR × IR) := do
  let zBody ← lamM X fun z=>lamM (X⇒X) fun _=>lamM ((N⇒X)⇒X) fun _=>pure z
  let zero := IR.gen false zBody
  let succ ← lamM O fun t=>do
    let body ← lamM X fun z=>lamM (X⇒X) fun s=>lamM ((N⇒X)⇒X) fun l=>
      pure (s@@foldIR t z s l)
    pure (.gen false body)
  let lim ← lamM (N⇒O) fun f=>do
    let body ← lamM X fun z=>lamM (X⇒X) fun s=>lamM ((N⇒X)⇒X) fun l=>do
      let g ← lamM N fun n=>pure (foldIR (f@@n) z s l)
      pure (l@@g)
    pure (.gen false body)
  let one := succ@@zero
  let add ← lamM O fun a=>lamM O fun b=>pure (foldIR b a succ lim)
  let times ← lamM O fun a=>do
    let callback ← lamM N fun n=>do
      let step ← lamM N fun _=>lamM O fun x=>pure (add@@x@@a)
      pure (.recur n zero step)
    pure (lim@@callback)
  let exp ← lamM O fun a=>pure (foldIR a one times lim)
  let common ← lamM Family fun h=>lamM O fun a=>do
    let callback ← lamM N fun n=>do
      let step ← lamM N fun i=>lamM O fun x=>
        pure (succ@@(h@@(.prim 0 i (.num 0))@@x))
      pure (.recur n (succ@@a) step)
    pure (lim@@callback)
  let enum ← lamM Family fun h=>lamM O fun a=>
    pure (foldIR a (common@@h@@zero) (common@@h) lim)
  let veblen ← lamM O fun a=>do
    let next ← lamM H fun h=>do
      let family ← lamM N fun _=>pure h
      pure (enum@@family)
    pure (foldIR a exp next enum)
  let cb ← lamM N fun n=>do
    let step ← lamM N fun _=>lamM O fun a=>pure (veblen@@a@@zero)
    pure (.recur n one step)
  let gamma := lim@@cb
  let sz ← lamM N fun _=>pure (.num 0)
  let ss ← lamM Susp fun t=>lamM N fun _=>pure (t@@.draw)
  let sl ← lamM (N⇒Susp) fun f=>lamM N fun _=>pure (f@@.draw@@.num 0)
  let observe ← lamM O fun t=>pure (foldIR t sz ss sl@@.num 0)
  pure (observe@@gamma,observe@@(succ@@gamma))

def gammaIR : IR := ((inputs.run 0).1).1
def gammaSuccIR : IR := ((inputs.run 0).1).2

theorem gammaSourceExact : gammaIR.erase [] = some VeblenWitness.gammaProgram.term := rfl
theorem gammaSuccSourceExact : gammaSuccIR.erase [] = some VeblenWitness.gammaSuccProgram.term := rfl
def gammaFactor := compile gammaIR
def gammaSuccFactor := compile gammaSuccIR

#print axioms gammaSourceExact
#print axioms gammaSuccSourceExact
end PhysicalGammaReadable
