import ResourceAccounting.Sponsor.Calculus
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceCover
import SourceProofTransport.Indexed.StockIndexedUnifiedGuardSelector
import SourceProofTransport.Lazy.StockLazyUnifiedTheory

/-!
**Search terms** · source-issued sponsorship | all Stock heads | structural
source quote | independent application reserve | retained material
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockIndexedUnifiedGuardSelector (chooseGuardBody chooseGuardTotal)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceDepth (depth)
open StockLazyQuantRun (Recipe)

/- Every active instruction has a separate reserve. These tiny templates
express higher-order interactions solely by argument and result position.
In particular binders do not carry executable semantic dictionaries. -/
def send : Plan := .use (.slot 0) (.slot 1)
def take : Plan := .use (.slot 1) (.slot 0)
def give (v : Arg) : Arg := .one send v
def denyOut : Plan := .use (.slot 1) (.one take (give (.slot 0)))
def affirmOut : Plan := .use (give (.slot 0)) (.slot 1)
def selectBody : Plan := .use (.slot 1) (.one send (.slot 0))
def passLine : Plan := .use (.slot 1) (.slot 2)
def useLine : Plan := .use (give .unit) (.slot 1)

def lineArgs : List (Role × Nat) → Arg → Arg
  | [],q => q
  | (_,i)::rest,q => .two passLine (.slot i) (lineArgs rest q)

def chargeLine {x y : E} (l : ILine k F x y) (q : Arg) : Plan :=
  .use (lineArgs l.hypotheses q) .unit

def thin (is : List Nat) (p : Plan) : Plan := .reserve (.route is p)
def cut (l r : Plan) : Plan := .reserve (.push (.fn l) r)
def splitAt (i : Nat) (p : Plan) : Plan := .reserve (.use (.slot i) (.fn (.split p)))
def offer (i : Nat) (l r : Plan) : Plan :=
  .reserve (.use (give (.pair (.fn l) (.fn r))) (.slot i))
def family (i : Nat) (p : Plan) : Plan := .reserve (.use (give (.fn p)) (.slot i))
def extend (i : Nat) (method body : Plan) : Plan :=
  .reserve (.push (.one method (.slot i)) body)
def aliasAt (i : Nat) (p : Plan) : Plan := .reserve (.push (.slot i) p)
def haltAt (i : Nat) : Plan := .reserve (.use (.slot i) (.one .stop .unit))
def link (i j : Nat) : Plan := .reserve (.use (.slot i) (.slot j))

/-- All child expressions are built at issue, including unused arms. -/
def instruction {Y : Frame → Type} (sub : ∀ {J}, Y J → Plan) : Instr Y k F → Plan
  | .thin m q => thin (routeIndices m) (sub q)
  | .cut _ _ _ _ l r => cut (sub l) (sub r)
  | .andT _ _ _ _ h p => splitAt h.slot (sub p)
  | .andF _ _ _ _ h l r => offer h.slot (sub l) (sub r)
  | .fresh _ _ _ _ h _ p => family h.slot (sub p)
  | .notT _ _ h p => extend h.slot denyOut (sub p)
  | .notF _ _ h p => extend h.slot affirmOut (sub p)
  | .allT _ _ _ _ h _ p => extend h.slot selectBody (sub p)
  | .betaT _ _ _ _ h p => aliasAt h.slot (sub p)
  | .betaF _ _ _ _ h p => aliasAt h.slot (sub p)
  | .bot h => haltAt h.slot
  | .ident _ _ a b => link a.slot b.slot
  | .clashE l h => .reserve (chargeLine l (.one useLine (.slot h.slot)))
  | .impossible _ l => .reserve (chargeLine l (.one .stop .unit))

def literal : {F : Frame} → Full.ITree k F → Plan
  | _,.thin m q => thin (routeIndices m) (literal q)
  | _,.cut _ _ _ _ l r => cut (literal l) (literal r)
  | _,.andT _ _ _ _ h p => splitAt h.slot (literal p)
  | _,.andF _ _ _ _ h l r => offer h.slot (literal l) (literal r)
  | _,.fresh _ _ _ _ h _ p => family h.slot (literal p)
  | _,.notT _ _ h p => extend h.slot denyOut (literal p)
  | _,.notF _ _ h p => extend h.slot affirmOut (literal p)
  | _,.allT _ _ _ _ h _ p => extend h.slot selectBody (literal p)
  | _,.betaT _ _ _ _ h p => aliasAt h.slot (literal p)
  | _,.betaF _ _ _ _ h p => aliasAt h.slot (literal p)
  | _,.bot h => haltAt h.slot
  | _,.ident _ _ a b => link a.slot b.slot
  | _,.clashE l h => .reserve (chargeLine l (.one useLine (.slot h.slot)))
  | _,.impossible _ l => .reserve (chargeLine l (.one .stop .unit))
termination_by structural _ t => t

/-- The actual internal providers, run only on the unmounted source.
Both outputs are independent of the future capture and its valuation. -/
def guardBody (hk : 1 < k) (g : Guard R k F) : StockLazyUnifiedGuardPublish.GuardBody g :=
  (chooseGuardBody g).get (Option.isSome_iff_exists.mpr (chooseGuardTotal hk g))

theorem guard_eq (hk : 1 < k) (g : Guard R k F) :
    chooseGuardBody g = some (guardBody hk g) := (Option.some_get _).symm

def install {u : Handle R k F} (l : Leaf u) :=
  StockPreparedReady.prepareStart l.seal StockAllTheoryReadyUnified.policy F l.exactRoof

theorem install_total (hk : 1 < k) {u : Handle R k F} (l : Leaf u) :
    (install l).isSome = true := by
  let p : Pending R k F := ⟨F,F,u,l,.named F,Env.seed F⟩
  obtain ⟨q,success⟩ := p.originalPolicyTotal hk
  change (install l).map p.resume = some q at success
  cases h : install l with
  | some => rfl
  | none => rw [h] at success; contradiction

def material (hk : 1 < k) {u : Handle R k F} (l : Leaf u) : Full.ITree k F :=
  Eq.mp (congrArg (fun j => StockReadyAll.SourceTree j F) l.exactHeight)
    ((install l).get (install_total hk l)).machine.typed

theorem material_eq (hk : 1 < k) (p : Pending R k C) :
    p.attempt StockAllTheoryReadyUnified.policy =
      some (.exec (p.mount.install (.ready (material hk p.leaf))) p.env) :=
  p.attempt_exact _ _ (Option.some_get (install_total hk p.leaf)).symm

def head (hk : 1 < k) (sub : ∀ {J}, Code R k J → Plan) : Head R k F → Plan
  | .rule i => instruction sub i
  | .ident a b => link a.slot b.slot
  | .guard g _ => .reserve (literal (guardBody hk g).body)
  | .demand l _ => .reserve (literal (material hk l))
  | .uncompiled .. => .stop

def recipe (src : Locator R k → Plan) : {F : Frame} → Recipe R k F → Plan
  | _,.view v => thin (routeIndices v.pull) (src ⟨_,v.h⟩)
  | _,.notF _ _ h p => extend h.slot affirmOut (recipe src p)
  | _,.notT _ _ h p => extend h.slot denyOut (recipe src p)
  | _,.andT _ _ _ _ h p => splitAt h.slot (recipe src p)
termination_by structural _ t => t

def wrap : Sleeve k F D → Plan → Plan
  | .notT _ _ h,p => extend h.slot denyOut p
  | .notF _ _ h,p => extend h.slot affirmOut p
  | .andT _ _ _ _ h,p => splitAt h.slot p
  | .fresh _ _ _ _ h _,p => family h.slot p
  | .allT _ _ _ _ h _,p => extend h.slot selectBody p

def outer (hk : 1 < k) (src : Locator R k → Plan) : {F : Frame} → Code R k F → Plan
  | F,.authored h => src ⟨F,h⟩
  | _,.view v => thin (routeIndices v.pull) (src ⟨_,v.h⟩)
  | _,.recipe r => recipe src r
  | _,.sleeve s t => wrap s (outer hk src t)
  | _,.fork _ _ _ _ h l r => offer h.slot (outer hk src l) (outer hk src r)
  | _,.guard g => .reserve (literal (guardBody hk g).body)
  | _,.ready t => literal t
  | _,.paint _ t => outer hk src t
  | _,.cast _ t => outer hk src t
termination_by structural _ t => t

/-- Only original source pointers use this fuel. All generated shells and
all selected literal syntax are traversed by their own structural folds. -/
def atDepth (hk : 1 < k) : Nat → Locator R k → Plan
  | 0,_ => .stop
  | n+1,x => head hk (outer hk (atDepth hk n)) (originalHead hk x.2)

def authored (hk : 1 < k) (x : Locator R k) : Plan := atDepth hk (depth x) x
def write (hk : 1 < k) (c : Code R k F) : Plan := outer hk (authored hk) c

#print axioms write
#print axioms install_total
#print axioms material_eq

end StockSponsor
