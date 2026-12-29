import SourceProofTransport.Indexed.StockIndexedUnifiedPRPaint
import SourceProofTransport.Indexed.StockIndexedUnifiedPRThin

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedFiniteWords
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedFront (Code Guard Sleeve)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyUnifiedCommand (Cmd)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRScaffold (nodeCode vec)
open StockReadyMath (Zig rootBeta)

/-- The immutable arena boundary is explicit. These references need a
separate certified, injective decoder on the selected root once used as
global codes. A ready reply stores a literal subtree, not a provider
function; forcing that opcode is separately implemented. -/
structure ArenaWords (R : Root) (k : Nat) where
  handle : {F : Frame} → Handle R k F → Nat
  guard : {F : Frame} → Guard R k F → Nat

def roleWord (r : Role) : Nat := nodeCode 16 [vec r.source,vec r.localPath]
def signWord : Signed → Nat
  | .pos a => nodeCode 17 [termWord a]
  | .neg a => nodeCode 18 [termWord a]
def rowWord (r : Row) : Nat := nodeCode 19 [roleWord r.role,signWord r.sign]
def frameWord (F : Frame) : Nat := vec (F.map rowWord)
def readWord {F : Frame} {r : Role} {a : Signed} (p : Read F r a) : Nat :=
  nodeCode 20 [p.slot,roleWord r,signWord a]
def thinWord {F D : Frame} : ThinMap F D → Nat
  | .nil => 0
  | .cons p tail => nodeCode 21 [readWord p,thinWord tail]
def bindingWord {k : Nat} (b : StockScopeReady.Binding k) : Nat :=
  nodeCode 22 [b.sort,b.key,termWord b.term]
def renWord {k : Nat} (rho : StockScopeReady.Ren k) : Nat := vec (rho.map bindingWord)

def viewWord {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) (v : View R k F) : Nat :=
  nodeCode 23 [frameWord v.canonical,W.handle v.h,thinWord v.pull]

def recipeWord {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) :
    StockLazyQuantRun.Recipe R k F → Nat
  | .view v => nodeCode 24 [viewWord W v]
  | .notF a r p b => nodeCode 25 [termWord a,roleWord r,readWord p,recipeWord W b]
  | .andT a b l r p q => nodeCode 26 [termWord a,termWord b,roleWord l,roleWord r,readWord p,recipeWord W q]
  | .notT a r p b => nodeCode 27 [termWord a,roleWord r,readWord p,recipeWord W b]

def sleeveWord {k : Nat} {F D : Frame} : Sleeve k F D → Nat
  | .notT a r p => nodeCode 28 [termWord a,roleWord r,readWord p]
  | .notF a r p => nodeCode 29 [termWord a,roleWord r,readWord p]
  | .andT a b l r p => nodeCode 30 [termWord a,termWord b,roleWord l,roleWord r,readWord p]
  | .fresh s a n r p _ => nodeCode 31 [s,termWord a,n,roleWord r,readWord p]
  | .allT s a t r p _ => nodeCode 32 [s,termWord a,termWord t,roleWord r,readWord p]

def lineWord {k : Nat} {F : Frame} {a b : E} : Full.ILine k F a b → Nat
  | .hyp x y p => nodeCode 42 [termWord x,termWord y,readWord p]
  | .refl x _ => nodeCode 43 [termWord x]
  | .sym d => nodeCode 44 [lineWord d]
  | .trans d e => nodeCode 45 [lineWord d,lineWord e]
  | .succ d => nodeCode 46 [lineWord d]
  | .add d e => nodeCode 47 [lineWord d,lineWord e]
  | .mul d e => nodeCode 48 [lineWord d,lineWord e]
  | .inj x y d => nodeCode 49 [termWord x,termWord y,lineWord d]
  | .addZ x _ => nodeCode 50 [termWord x]
  | .addS x y _ _ => nodeCode 51 [termWord x,termWord y]
  | .mulZ x _ => nodeCode 52 [termWord x]
  | .mulS x y _ _ => nodeCode 53 [termWord x,termWord y]

def treeWord {k : Nat} {F : Frame} : Full.ITree k F → Nat
  | .bot p => nodeCode 90 [readWord p]
  | .ident x y p q => nodeCode 91 [termWord x,termWord y,readWord p,readWord q]
  | .clashE d p => nodeCode 92 [lineWord d,readWord p]
  | .impossible x d => nodeCode 93 [termWord x,lineWord d]
  | .notT a r p t => nodeCode 94 [termWord a,roleWord r,readWord p,treeWord t]
  | .notF a r p t => nodeCode 95 [termWord a,roleWord r,readWord p,treeWord t]
  | .andT a b l r p t => nodeCode 96 [termWord a,termWord b,roleWord l,roleWord r,readWord p,treeWord t]
  | .andF a b l r p t u => nodeCode 97 [termWord a,termWord b,roleWord l,roleWord r,readWord p,treeWord t,treeWord u]
  | .allT s a w r p _ t => nodeCode 98 [s,termWord a,termWord w,roleWord r,readWord p,treeWord t]
  | .fresh s a n r p _ t => nodeCode 99 [s,termWord a,n,roleWord r,readWord p,treeWord t]
  | .betaT s a w r p t => nodeCode 100 [s,termWord a,termWord w,roleWord r,readWord p,treeWord t]
  | .betaF s a w r p t => nodeCode 101 [s,termWord a,termWord w,roleWord r,readWord p,treeWord t]
  | .thin map t => nodeCode 102 [thinWord map,treeWord t]
  | .cut a l r _ t u => nodeCode 103 [termWord a,roleWord l,roleWord r,treeWord t,treeWord u]

def codeWord {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) : Code R k F → Nat
  | .authored h => nodeCode 33 [frameWord F,W.handle h]
  | .view v => nodeCode 34 [frameWord F,viewWord W v]
  | .recipe r => nodeCode 35 [frameWord F,recipeWord W r]
  | .sleeve s p => nodeCode 36 [frameWord F,sleeveWord s,codeWord W p]
  | .fork a b l r p L T => nodeCode 37 [frameWord F,termWord a,termWord b,roleWord l,roleWord r,
      readWord p,codeWord W L,codeWord W T]
  | .guard g => nodeCode 38 [frameWord F,W.guard g]
  | .ready p => nodeCode 39 [frameWord F,treeWord p]
  | .paint rho p => nodeCode 40 [renWord rho,codeWord W p]
  | .cast _ p => nodeCode 41 [codeWord W p]
termination_by structural p => p

def zigWord {a b : E} {n : Nat} : Zig rootBeta a b n → Nat
  | .nil x => nodeCode 54 [termWord x]
  | .forth (x:=x) _ z => nodeCode 55 [termWord x,zigWord z]
  | .back (x:=x) _ z => nodeCode 56 [termWord x,zigWord z]

def captureWord (F : Frame) (rows : List Nat) : Nat :=
  nodeCode 57 [frameWord F,vec rows]

mutual
def cellWord {R : Root} {k : Nat} {C : Frame} {m : Signed} (W : ArenaWords R k) :
    Cell (Code R k) k C m → Nat
  | .neutral p => nodeCode 58 [readWord p]
  | .clos (a:=a) (F:=F) (r:=r) p g =>
      nodeCode 59 [termWord a,roleWord r,codeWord W p,captureWord F (envWords W g)]
  | .pair p q => nodeCode 60 [cellWord W p,cellWord W q]
  | .split (a:=a) (b:=b) (F:=F) (l:=l) (r:=r) p g =>
      nodeCode 61 [termWord a,termWord b,roleWord l,roleWord r,codeWord W p,captureWord F (envWords W g)]
  | .family (s:=s) (n:=n) (a:=a) (F:=F) (r:=r) _ _ p g =>
      nodeCode 62 [s,n,termWord a,roleWord r,codeWord W p,captureWord F (envWords W g)]
  | .deny p => nodeCode 63 [cellWord W p]
  | .affirm p => nodeCode 64 [cellWord W p]
  | .negOut p => nodeCode 65 [cellWord W p]
  | .posOut p => nodeCode 66 [cellWord W p]
  | .specOut (s:=s) (a:=a) t _ p => nodeCode 67 [s,termWord a,termWord t,cellWord W p]
  | .request (s:=s) (a:=a) t _ p => nodeCode 68 [s,termWord a,termWord t,cellWord W p]
  | .line p => nodeCode 69 [lineWord p]
  | .takeLine j => nodeCode 70 [kontWord W j]
  | .stop => nodeCode 71 []
  | .castP z p => nodeCode 72 [zigWord z,cellWord W p]
  | .castN z p => nodeCode 73 [zigWord z,cellWord W p]
termination_by structural p => p

def envWords {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k) :
    Env (Code R k) k C F → List Nat
  | .nil => []
  | .cons v t => cellWord W v :: envWords W t
termination_by structural g => g

def kontWord {R : Root} {k : Nat} {C : Frame} {x y : E} (W : ArenaWords R k) :
    Kont (Code R k) k C x y → Nat
  | .use p => nodeCode 74 [cellWord W p]
  | .refute x => nodeCode 75 [termWord x]
  | .sym j => nodeCode 76 [kontWord W j]
  | .succ j => nodeCode 77 [kontWord W j]
  | .inj j => nodeCode 78 [kontWord W j]
  | .transL (F:=F) d g j => nodeCode 79 [lineWord d,captureWord F (envWords W g),kontWord W j]
  | .transR d j => nodeCode 80 [lineWord d,kontWord W j]
  | .addL (F:=F) d g j => nodeCode 81 [lineWord d,captureWord F (envWords W g),kontWord W j]
  | .addR d j => nodeCode 82 [lineWord d,kontWord W j]
  | .mulL (F:=F) d g j => nodeCode 83 [lineWord d,captureWord F (envWords W g),kontWord W j]
  | .mulR d j => nodeCode 84 [lineWord d,kontWord W j]
termination_by structural j => j
end

def commandWord {R : Root} {k : Nat} {C : Frame} (W : ArenaWords R k) : Cmd (Code R k) k C → Nat
  | .exec (F:=F) p g => nodeCode 85 [frameWord C,codeWord W p,captureWord F (envWords W g)]
  | .play p q z => nodeCode 86 [frameWord C,cellWord W p,cellWord W q,zigWord z]
  | .arith (F:=F) d g j => nodeCode 87 [frameWord C,lineWord d,captureWord F (envWords W g),kontWord W j]
  | .retLine d j => nodeCode 88 [frameWord C,lineWord d,kontWord W j]

theorem envWordsExact {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k)
    (g : Env (Code R k) k C F) : envWords W g = StockIndexedUnifiedPRThin.words (cellWord W) g := by
  cases g with
  | nil => rfl
  | cons v tail =>
    change cellWord W v :: envWords W tail = cellWord W v :: StockIndexedUnifiedPRThin.words (cellWord W) tail
    exact congrArg (List.cons (cellWord W v)) (envWordsExact W tail)
termination_by structural g

theorem paintWordExact {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k)
    (rho : StockScopeReady.Ren k) (p : Code R k F) :
    codeWord W (.paint rho p) = nodeCode 40 [renWord rho,codeWord W p] := rfl

#print axioms envWordsExact
#print axioms paintWordExact
end StockIndexedUnifiedFiniteWords
