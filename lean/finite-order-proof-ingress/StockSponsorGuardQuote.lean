import SourceProofTransport.Sponsor.StockSponsorGuardKeys
/-!
**Search terms** · guard sponsorship | pinned first two reads |
original witness key | shifted positive occurrence | finite Number kit |
static plan under a new quantifier prefix

The outer negative slot is zero. The positive read is the old
guard slot plus one, since the fresh rule has already enlarged the
frame. The remaining tree is charged by the ordinary selector.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockLogicalInput23 (GuardKey GuardRequest GuardBasis variableKey keyIndex guardKeys provideGuard)
open StockLazyUnifiedFront (Guard)
open StockSourceGuardTotal (K)
open StockLazyUnifiedGuardPublish (GuardBody variableFormula)
open StockIndexedUnifiedGuardSelector (chooseGuardBody variableCandidate)
open StockTheoryLeafEnvelope (nominal Binder)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (prepareNumber)
open RichGentzen.Internal (CutTree)


namespace Port

def peel : Tree → Tree × E
  | .fresh s a n p => (p,E.plug (.p s n) 0 a)
  | .allT _ _ _ p => (p,.bot)
  | _ => (.bot,.bot)

def stub : Rep u (fun _ => (Tree.bot,E.bot)) := Rep.Tree_bot.pair Rep.E_bot

def peelRules : TreeRec.Rules (fun t (_ : Nat) => peel t) where
  botCase _ := stub.finish
  clashCase _ _ _ := stub.finish
  clashECase _ _ := stub.finish
  impossibleCase _ _ _ := stub.finish
  notTCase _ _ _ _ := stub.finish
  notFCase _ _ _ _ := stub.finish
  andTCase _ _ _ _ _ := stub.finish
  andFCase _ _ _ _ _ _ _ := stub.finish
  allTCase _ _ _ _ p _ := (p.pair Rep.E_bot).finish
  freshCase _ s a n p _ := (p.pair ((s.E_p n).E_plug (Rep.K 0) a)).finish
  betaTCase _ _ _ _ _ _ := stub.finish
  betaFCase _ _ _ _ _ _ := stub.finish

def pin (i : Nat) (C : Br) (t : Tree) : Plan :=
  let e := (peel t).2
  family 0 (extend (i+1) selectBody (fromTree (peel (peel t).1).1 (pos e::neg e::C)))

def variablePlan (c : Ctx) (w : Tm) (m : Nat) (a : E) (C : Br) :=
  let q := (variableKey w).getD ⟨.nat,0⟩
  pin (m + coord q (guardKeys c)) C (StockCanonicalSpec.identity a C)

def numericPlan (l : Scope) (c : Ctx) (w : Tm) (m : Nat) (C : Br) :=
  let ν := Scope.names l
  let L := selfLayout ν c m
  fromTree (Numerals.number (Numerals.describe ν L (digit w)) C) C

def quote (l : Scope) (c : Ctx) (w : Tm) (m : Nat) (a : E) (C : Br) :=
  if (variableKey w).isSome then variablePlan c w m a C else numericPlan l c w m C

def prior (p : GuardRequest) := Scope.trace (p.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))
def request (p : GuardRequest) :=
  quote (prior p) p.context p.witness p.prefixLen p.negative p.goal

end Port

open Port

def Rep.Port_peel {a : X → Tree} (p : Rep u a) : Rep u (fun x => peel (a x)) :=
  TreeRec.applyAt peelRules p (Rep.K 0)

def Rep.Port_pin {a : X → Nat} {b : X → Br} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Port.pin (a x) (b x) (c x)) := by
  simp only [Port.pin]
  assemble_words

def Rep.Port_variablePlan {c : X → Ctx} {w : X → Tm} {a : X → E} {b : X → Br}
    (p : Rep u c) (t : Rep u w) (n : Rep u v) (e : Rep u a) (z : Rep u b) :
    Rep u (fun x => variablePlan (c x) (w x) (v x) (a x) (b x)) := by
  have key := t.StockLogicalInput23_variableKey.getD (Rep.sortNat.GuardKey_mk (Rep.K 0))
  exact (n.sum (key.Port_coord p.StockLogicalInput23_guardKeys)).Port_pin z
    (e.StockCanonicalSpec_identity z)

def Rep.Port_numericPlan {l : X → Scope} {c : X → Ctx} {w : X → Tm} {b : X → Br}
    (h : Rep u l) (p : Rep u c) (t : Rep u w) (n : Rep u v) (z : Rep u b) :
    Rep u (fun x => numericPlan (l x) (c x) (w x) (v x) (b x)) := by
  have lay := Rep.StockTheoryNatCovKits_selfLayout (ν:=fun x => Scope.names (l x)) h.namesNat p n
  have dig := Rep.describe (ν:=fun x => Scope.names (l x)) h.namesNat lay t.Port_digit
  exact (dig.Numerals_number z).Static_fromTree z

def Rep.Port_quote {l : X → Scope} {c : X → Ctx} {w : X → Tm} {a : X → E} {b : X → Br}
    (h : Rep u l) (p : Rep u c) (t : Rep u w) (n : Rep u v) (e : Rep u a) (z : Rep u b) :
    Rep u (fun x => quote (l x) (c x) (w x) (v x) (a x) (b x)) :=
  t.StockLogicalInput23_variableKey.isSome.ifBit (p.Port_variablePlan t n e z)
    (h.Port_numericPlan p t n z)

#print axioms Rep.Port_quote

end StockSponsor.Static
