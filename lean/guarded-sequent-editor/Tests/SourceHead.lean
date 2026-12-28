import GuardedSequentEditor.SourceHead.Select
set_option autoImplicit false
namespace SourceHeadFixture
open Z3Source StockTheoryLeafEnvelope StockIndexedCutTree
open RichGentzen RichGentzen.Signed
open StockSponsor.Live.Gentzen (Input)
open StockLazyShellLocal
open StockLazyUnifiedCommand StockLazyUnifiedCell
open GuardedSequentEditor.SourceHead

def localCut : Pf := .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))
def cutInputRoot : Input 2 := ⟨by decide,⟨Ctx.z2,localCut⟩,rfl,⟨[.bot],[.bot]⟩,by decide⟩
def andInputRoot : Input 2 := ⟨by decide,⟨Ctx.z2,.andR (.id .bot) (.id .bot)⟩,rfl,⟨[.bot],[.and .bot .bot]⟩,by decide⟩
def idInputRoot : Input 2 := ⟨by decide,⟨Ctx.z2,.id .bot⟩,rfl,⟨[.bot],[.bot]⟩,by decide⟩
def botInputRoot : Input 2 := ⟨by decide,⟨Ctx.z2,.botL⟩,rfl,⟨[.bot],[]⟩,by decide⟩
def weakInputRoot : Input 2 := ⟨by decide,⟨Ctx.z2,.wkL .bot (.id .bot)⟩,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩

def issued (i : Input 2) := select i.high i.handle

def thinSlots {C F : Frame} : ThinMap C F → List Nat
  | .nil => []
  | .cons r m => r.slot :: thinSlots m

def summary {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} :
    Selected R k F u → Option (List (List Nat))
  | .shell (.cut _ _ _ _ L R) | .shell (.andF _ _ _ _ _ L R) =>
    some [L.h.source.path,R.h.source.path,L.h.source.cursor.targetPath,R.h.source.cursor.targetPath,
          thinSlots L.pull,thinSlots R.pull]
  | _ => none

example : ((issued cutInputRoot).bind (fun s => summary s)) =
    some [[0],[1],[0,0],[1,0],[1,0,2],[0,1,2]] := by decide
def armSummary {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (right : Bool) : Selected R k F u → Option (List (List Nat))
  | .shell (.cut _ _ _ _ L R) | .shell (.andF _ _ _ _ _ L R) =>
    if right then some [R.h.source.path,R.h.source.cursor.targetPath,thinSlots R.pull]
    else some [L.h.source.path,L.h.source.cursor.targetPath,thinSlots L.pull]
  | _ => none

example : ((issued andInputRoot).bind (fun s => armSummary false s)) =
    some [[0],[0,0],[1,0]] := by decide
example : ((issued andInputRoot).bind (fun s => armSummary true s)) =
    some [[1],[1,0],[1,0]] := by decide

def selectedType {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} :
    Selected R k F u → Nat × List Nat
  | .shell (.cut ..) => (0,[])
  | .shell (.andF ..) => (1,[])
  | .terminal (.ident _ _ p q _) => (2,[p.slot,q.slot])
  | .terminal (.bot _ p) => (3,[p.slot])

example : (issued idInputRoot).map selectedType = some (2,[0,1]) := by decide
example : (issued botInputRoot).map selectedType = some (3,[0]) := by decide
example : (issued weakInputRoot).isNone = true := rfl

/-- Actual immediate command using the two authored source View children,
not a placeholder arbitrary Code value. -/
def command (i : Input 2) :=
  (issued i).map (fun s => enter (Code := View i.root i.root.context.length) (fun v => v) s (Env.seed _))

def cellSource {R : Root} {k : Nat} {F : Frame} {m : Signed} :
    Cell (View R k) k F m → Option Z3Source.Site
  | .clos h _ => some h.h.source.path
  | _ => none

def frontSource {R : Root} {k : Nat} {F D : Frame} :
    Env (View R k) k F D → Option Z3Source.Site
  | .cons h _ => cellSource h
  | .nil => none

def retained {R : Root} {k : Nat} {F : Frame} :
    Cmd (View R k) k F → Option (Z3Source.Site × Z3Source.Site)
  | .exec right env => (frontSource env).map (fun l => (l,right.h.source.path))
  | .play (.pair left right) _ _ => do
      let l ← cellSource left
      let r ← cellSource right
      pure (l,r)
  | _ => none

example : ((command cutInputRoot).bind (fun c => retained c)) = some ([0],[1]) := by decide
example : ((command andInputRoot).bind (fun c => retained c)) = some ([0],[1]) := by decide

#print axioms issued
#print axioms command
end SourceHeadFixture
