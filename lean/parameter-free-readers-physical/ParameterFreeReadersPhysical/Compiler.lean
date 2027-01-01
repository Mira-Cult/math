import GradedClocks.ClosedOpening.TypedFactor
import ParameterFreeReaders.VeblenWitness.TypedSource

/-! Explicit annotated reader front end for the grade-zero physical clock.
The output is checked again by the actual board compiler. Semantic
preservation of this front end is a separate theorem. -/
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Raw
set_option autoImplicit false

inductive IR where
  | var (i : Nat) (a : Form)
  | lam (i : Nat) (a : Form) (t : IR)
  | app (f x : IR)
  | gen (stored : Bool) (t : IR)
  | spec (f : IR) (a : Form)
  | num (n : Nat)
  | draw
  | recur (n z s : IR)
  | prim (c : Nat) (x y : IR)
  | port (f : IR)
  | endMark

def IR.form : IR→Form
  | .var _ a=>a
  | .lam _ a t=>.arr a t.form
  | .app f _=>match f.form with
    | .arr _ b=>b
    | _=>.out
  | .gen stored t=>if stored then .fold t.form else .closed t.form
  | .spec f a=>match f.form.body with
    | some b=>Form.plug a b
    | none=>.out
  | .num _ | .draw | .prim .. => Form.numeral
  | .recur _ z _=>z.form
  | .port _ | .endMark=>.out

def IR.maxName : IR→Nat
  | .var i _=>i
  | .lam i _ t=>max i t.maxName
  | .app f x | .prim _ f x=>max f.maxName x.maxName
  | .gen _ t | .spec t _ | .port t=>t.maxName
  | .recur n z s=>max n.maxName (max z.maxName s.maxName)
  | _=>0

def findName (i : Nat) : List Nat→Option Nat
  | []=>none
  | j::js=>if i=j then some 0 else (findName i js).map Nat.succ

/-- Erasure to the literal source language. CPS-only port/end nodes
have no reader erasure. -/
def IR.erase (Γ : List Nat) : IR→Option Term
  | .var i _=> (findName i Γ).map Term.var
  | .lam i _ t=> (t.erase (i::Γ)).map Term.lam
  | .app f x=>do some (.app (←f.erase Γ) (←x.erase Γ))
  | .gen _ t=> (t.erase Γ).map Term.gen
  | .spec t _=> (t.erase Γ).map Term.spec
  | .num n=>some (.num n)
  | .draw=>some .draw
  | .recur n z s=>do some (.recur (←n.erase Γ) (←z.erase Γ) (←s.erase Γ))
  | .prim c x y=>do some (.prim c (←x.erase Γ) (←y.erase Γ))
  | _=>none

abbrev Build := StateM Nat
abbrev N : Form := Form.numeral
abbrev X : Form := .slot 0
abbrev A := Form.arr
local infixr:55 " ⇒ " => A
local infixl:65 " @@" => IR.app

def fresh : Build Nat := do
  let i ← get
  set (i+1)
  pure i

def lamM (a : Form) (f : IR→Build IR) : Build IR := do
  let i ← fresh
  pure (.lam i a (←f (.var i a)))

def letM (x : IR) (f : IR→Build IR) : Build IR := do
  pure ((←lamM x.form f) @@ x)

def numeral (n : Nat) : Build IR := do
  let b ← lamM (X⇒X) fun f=>lamM X fun x=>pure (Nat.rec x (fun _ t=>f@@t) n)
  pure (.gen true b)

def succN : Build IR := lamM N fun n=>do
  let b ← lamM (X⇒X) fun f=>lamM X fun x=>pure (f@@(.spec n X@@f@@x))
  pure (.gen true b)

abbrev Pair : Form := (N⇒N⇒N)⇒N

def pair : Build IR := lamM N fun a=>lamM N fun b=>lamM (N⇒N⇒N) fun k=>pure (k@@a@@b)

def first : Build IR := lamM Pair fun p=>do
  let choose ← lamM N fun a=>lamM N fun _=>pure a
  pure (p@@choose)

def second : Build IR := lamM Pair fun p=>do
  let choose ← lamM N fun _=>lamM N fun b=>pure b
  pure (p@@choose)

def predecessor : Build IR := lamM N fun n=>do
  let f ← first
  let s ← second
  let z ← numeral 0
  let k ← pair
  let next ← lamM Pair fun p=>letM (s@@p) fun b=>do
    pure (k@@b@@((←succN)@@b))
  pure (f@@(.spec n Pair@@next@@(k@@z@@z)))

def ifZero (n z s : IR) : Build IR := do
  let k ← lamM z.form fun _=>pure s
  pure (.spec n z.form@@k@@z)

/-- Fixed primitive recursive dispatcher: inverse Cantor first
coordinate, from the literal diagonal recurrence. -/
def firstDecode : Build IR := lamM N fun n=>do
  let f ← first
  let s ← second
  let k ← pair
  let z ← numeral 0
  let next ← lamM Pair fun p=>letM (f@@p) fun a=>letM (s@@p) fun b=>do
    let yes := k@@((←succN)@@b)@@z
    let no := k@@((←predecessor)@@a)@@((←succN)@@b)
    ifZero a yes no
  pure (f@@(.spec n Pair@@next@@(k@@z@@z)))

/-- Homogeneous Church iteration. Count, base and step are already
named values by the surrounding CBV let-bindings. -/
def iterChurch (n z s : IR) : Build IR := do
  let q := N⇒z.form⇒z.form
  let base ← lamM N fun _=>lamM z.form fun a=>pure a
  let step ← lamM q fun k=>lamM N fun i=>lamM z.form fun a=>do
    pure (k@@((←succN)@@i)@@(s@@i@@a))
  pure (.spec n q@@step@@base@@(←numeral 0)@@z)

def church : IR→Build IR
  | .num n=>numeral n
  | .var i a=>pure (.var i a)
  | .draw=>pure .draw
  | .lam i a t=>do pure (.lam i a (←church t))
  | .app f x=>do pure ((←church f)@@(←church x))
  | .gen s t=>do pure (.gen s (←church t))
  | .spec t a=>do pure (.spec (←church t) a)
  | .recur n z s=>do
    let n' ← church n
    let z' ← church z
    let s' ← church s
    letM n' fun nn=>letM z' fun zz=>letM s' fun ss=>iterChurch nn zz ss
  | .prim c x y=>do
    let xx ← church x
    let yy ← church y
    -- The fixed dispatcher is code 0. Other codes are rejected by
    -- the source wrapper below, not silently reinterpreted.
    if c=0 then letM xx fun a=>letM yy fun _=>do pure ((←firstDecode)@@a)
    else pure (.prim c xx yy)
  | .port t=>do pure (.port (←church t))
  | .endMark=>pure .endMark

def C (a : Form) : Form := (a⇒.out)⇒.out

def V : Form→Form
  | .out=>.out
  | .slot i=>.slot i
  | .arr a b=>V a⇒C (V b)
  | .closed a=>.closed (C (V a))
  | .fold a=>.fold (C (V a))

/-- Raw reply numeral converted to the continuation-translated marked
numeral. Its only nonlocal captured value is the old raw stored fold. -/
def convert (raw : IR) : Build IR := do
  let body ← lamM (V ((X⇒X)⇒X⇒X)⇒.out) fun k0=>do
    let ff ← lamM (X⇒C X) fun f=>lamM ((X⇒C X)⇒.out) fun k1=>do
      let xx ← lamM X fun x=>lamM (X⇒.out) fun h=>do
        let step ← lamM (X⇒.out) fun c=>lamM X fun y=>pure (f@@y@@c)
        pure (.spec raw (X⇒.out)@@step@@h@@x)
      pure (k1@@xx)
    pure (k0@@ff)
  pure (.gen true body)

/-- CBV CPS, using the same lazy universal clause as the paper.
Unsupported post-Church nodes remain visibly rejected by factorization. -/
def cps : IR→IR→Build IR
  | .var i a,k=>pure (k@@.var i (V a))
  | .lam i a t,k=>do
    let b ← lamM (V t.form⇒.out) fun h=>cps t h
    pure (k@@.lam i (V a) b)
  | .app f x,k=>do
    let h ← lamM (V f.form) fun u=>do
      let h' ← lamM (V x.form) fun v=>pure (u@@v@@k)
      cps x h'
    cps f h
  | .gen stored t,k=>do
    let b ← lamM (V t.form⇒.out) fun h=>cps t h
    pure (k@@.gen stored b)
  | .spec (.var i f) a,k=>
    -- Administrative direct-value clause: no intermediate arrow with
    -- the bracketed numeral as its domain under a stored-fold mask.
    pure (.spec (.var i (V f)) (V a)@@k)
  | .spec t a,k=>do
    let h ← lamM (V t.form) fun u=>pure (.spec u (V a)@@k)
    cps t h
  | .draw,k=>do
    let f ← lamM N fun raw=>do pure (k@@(←convert raw))
    pure (.port f)
  | t,_=>pure t

def cpsSeed (t : IR) : Build IR := do
  let k ← lamM (V t.form) fun _=>pure .endMark
  cps t k

inductive PoolMark where
  | val (i : Nat) (a : Form)
  | port
  | dead
  deriving DecidableEq

def PoolMark.raise : PoolMark→PoolMark
  | .val i a=>.val i a.raise
  | e=>e

def PoolMark.freeze : PoolMark→PoolMark
  | .val i (.fold a)=>.val i (.fold a)
  | _=>.dead

def findMark (e : PoolMark) : List PoolMark→Option Nat
  | []=>none
  | a::as=>if a=e then some 0 else (findMark e as).map Nat.succ

/-- The grade-zero structure-preserving adapter of a Seal. No
unbounded recursion: the old binder body is the structural argument. -/
def adapter (b a : Form) : FactorPlan :=
  match b with
  | .arr x y=>
    .bind (.bind (.feed (Form.plug a y) (adapter y a)
      (.feed (Form.plug a x) (.pick 1) (.feed (Form.plug a x) (adapter x a) (.pick 0)))))
  | .closed c=>.bind (.bind (.feed c (adapter c (.slot 0)) (.replay (.closed c) (.pick 0))))
  | .fold c=>.bind (.bind (.feed c (adapter c (.slot 0)) (.replay (.fold c) (.pick 0))))
  | _=>.bind (.pick 0)

/-- Convert a marked CPS term to actual finite typed factor syntax.
Every generated declaration is subsequently checked by autoLaunch;
this function itself does not assert source typing or correctness. -/
def factor (ctx : List PoolMark) : IR→Option FactorPlan
  | .var i a=> (findMark (.val i a) ctx).map FactorPlan.pick
  | .lam i a t=> (factor (.val i a::ctx) t).map FactorPlan.bind
  | .app f x=>do some (.feed x.form (←factor ctx f) (←factor ctx x))
  | .gen s t=>
    (factor (ctx.map (if s then PoolMark.freeze else PoolMark.raise)) t).map FactorPlan.bind
  | .spec t a=>do
    let b ← t.form.body
    let u ← factor ctx t
    some (.feed (Form.plug a b) (adapter b a) (.seal t.form a u))
  | .port t=>do some (.feed t.form (.pick (←findMark .port ctx)) (←factor ctx t))
  | .endMark=> (findMark .port ctx).map FactorPlan.pick
  | _=>none

/-- The entire executable front end. It reads only annotated finite
source syntax; it neither enumerates proofs nor observes replies. -/
def compile (t : IR) : Option FactorPlan :=
  let (u,seed) := (church t).run (t.maxName+1)
  let (v,_) := (cpsSeed u).run seed
  factor [.port] v

end ParameterFreeReaders.PhysicalPlacement
