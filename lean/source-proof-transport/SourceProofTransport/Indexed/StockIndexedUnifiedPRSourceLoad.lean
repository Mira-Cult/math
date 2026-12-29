import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceLoad
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Request)
open StockLazyQuantRun (Recipe)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCommand (Instr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockIndexedUnifiedPRSourceArena
open StockIndexedUnifiedPRScope (bindSerial)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRTableAt (run3)
open StockIndexedUnifiedFiniteWords (commandWord)

def recipeRefs {R : Root} {k : Nat} {F : Frame} : Recipe R k F → List (Locator R k)
  | .view v => [⟨v.canonical,v.h⟩]
  | .notF _ _ _ q => recipeRefs q
  | .andT _ _ _ _ _ q => recipeRefs q
  | .notT _ _ _ q => recipeRefs q

def codeRefs {R : Root} {k : Nat} {F : Frame} : Code R k F → List (Locator R k)
  | .authored h => [⟨F,h⟩]
  | .view v => [⟨v.canonical,v.h⟩]
  | .recipe r => recipeRefs r
  | .sleeve _ q => codeRefs q
  | .fork _ _ _ _ _ p q => codeRefs p ++ codeRefs q
  | .guard _ => []
  | .ready _ => []
  | .paint _ q => codeRefs q
  | .cast _ q => codeRefs q
termination_by structural q => q

def instrRefs {R : Root} {k : Nat} {F : Frame} : Instr (Code R k) k F → List (Locator R k)
  | .thin _ q => codeRefs q
  | .cut _ _ _ _ p q => codeRefs p ++ codeRefs q
  | .andT _ _ _ _ _ q => codeRefs q
  | .andF _ _ _ _ _ p q => codeRefs p ++ codeRefs q
  | .fresh _ _ _ _ _ _ q => codeRefs q
  | .notT _ _ _ q => codeRefs q
  | .notF _ _ _ q => codeRefs q
  | .allT _ _ _ _ _ _ q => codeRefs q
  | .betaT _ _ _ _ _ q => codeRefs q
  | .betaF _ _ _ _ _ q => codeRefs q
  | .bot _ | .ident _ _ _ _ | .clashE _ _ | .impossible _ _ => []

def immediate {R : Root} {k : Nat} (hk : 1 < k) (h : Locator R k) : List (Locator R k) :=
  match originalHead hk h.2 with
  | .rule i => instrRefs i
  | _ => []

/-- A bounded static expansion of source-to-source descriptor pointers.
Even when it records both fork children, it never evaluates either
child, serves a selected proof, or consults a live execution state. -/
def loadPaths {R : Root} {k : Nat} (hk : 1 < k) :
    Nat → Locator R k → List (Locator R k)
  | 0,root => [root]
  | n+1,root => root :: (immediate hk root).flatMap (loadPaths hk n)

inductive StaticRoute {R : Root} {k : Nat} (hk : 1 < k) : Locator R k → Nat → Locator R k → Prop where
  | zero (h : Locator R k) : StaticRoute hk h 0 h
  | cons {src h dest : Locator R k} {n : Nat} :
      h ∈ immediate hk src → StaticRoute hk h n dest → StaticRoute hk src (n+1) dest

theorem loadedStatic {R : Root} {k : Nat} {hk : 1 < k} {root h : Locator R k} {n : Nat}
    (r : StaticRoute hk root n h) (fuel : Nat) (room : n ≤ fuel) : h ∈ loadPaths hk fuel root := by
  induction r generalizing fuel with
  | zero h => cases fuel <;> simp [loadPaths]
  | cons h r ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨_,h,ih fuel (by omega)⟩

theorem preloadedOriginal {R : Root} {k : Nat} (hk : 1 < k) (rootId : Nat)
    (guards : {F : Frame} → StockLazyUnifiedFront.Guard R k F → Nat)
    (requestWord : Request → Nat) (root : Locator R k) {F C : Frame} (h : Handle R k F)
    (env : StockLazyUnifiedCell.Env (Code R k) k C F) (fuel n : Nat)
    (r : StaticRoute hk root n ⟨F,h⟩) (room : n ≤ fuel) :
    let W := sourceEncoding rootId guards
    let atlas := rows hk W requestWord (loadPaths hk fuel root)
    run3 resolverPR (commandWord W (.exec (.authored h) env)) atlas.length (vec (atlas.map bindSerial)) =
      headWord W requestWord (revealHead hk (.authored h)) := by
  dsimp only
  exact revealOriginal hk (sourceEncoding rootId guards) requestWord (loadPaths hk fuel root) h env
    (canonicalCoverage rootId guards _ h (loadedStatic r fuel room))

#print axioms loadedStatic
#print axioms preloadedOriginal
end StockIndexedUnifiedPRSourceLoad
