import GuardedSequentEditor.Interaction.Spread
import GuardedSequentEditor.Draft.Root
set_option autoImplicit false
namespace InteractionFixture
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (canonicalRoot)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockSponsor.Live
open GuardedSequentEditor.Interaction (spread spread_children)

def sourceProof : Pf := .andR (.id .bot) (.id .bot)
def input : Input 2 := ⟨by decide,⟨Ctx.z2,sourceProof⟩,rfl,⟨[.bot],[.and .bot .bot]⟩,by decide⟩
def C : Frame := canonicalRoot input.root input.sequent

/-- A supplied code family; no source compiler is used by the local
neutral/positive-core interaction below. -/
def K (_ : Frame) := Unit
def ops : ScopeOps K 2 where
  rebase := fun _ _ _ _ => ()
  specialize := fun _ _ _ _ => ()

def posRead : Read C ⟨[],[1,0]⟩ (pos .bot) := ⟨0,rfl⟩
def negRead : Read C ⟨[],[2,0]⟩ (neg (.conj .bot .bot)) := ⟨1,rfl⟩
def p : Cell K 2 C (pos (.conj .bot .bot)) :=
  .pair (.neutral posRead) (.neutral posRead)
def q : Cell K 2 C (neg (.conj .bot .bot)) := .neutral negRead
def action : Action K 2 C := playStep ops p q (.nil _)
def splitDraft := spread action

example : splitDraft.todo.length = 2 := rfl
example : splitDraft.first.map Prod.fst = some [false] := rfl
example : (splitDraft.localAt [true]).isSome = true := rfl
example : splitDraft.todo = StockLazyUnifiedSafe.children action := spread_children action

/-- Only the actual local play transition is used; the other command
modes remain suspended (not claimed to have been reduced). -/
def reducePlay {D : Frame} (c : Cmd K 2 D) : Draft 2 (Cmd K 2) D :=
  match c with
  | .play u v z => spread (playStep ops u v z)
  | _ => .port c

def firstEdit := splitDraft.put reducePlay [false]
def secondEdit := firstEdit.put reducePlay [true]
example : firstEdit.first.map Prod.fst = some [true] := rfl
example : firstEdit.todo.length = 1 := rfl
example : firstEdit.used [false] := by trivial
example : secondEdit.used [false] := Draft.stable reducePlay firstEdit [true] [false] (by trivial)
example : secondEdit.todo = [] := rfl

def result : {t : RichGentzen.Tree // t.check 2 (bracket C) = true} :=
  secondEdit.finish (well_iff.mp input.handle.sorted) rfl
example : result.val.check 2 input.goal = true := by
  rw [← input.suspendedRoot.2.2.2]
  exact result.property

/-- Literal principal pair/split interaction; the two prior cells are
the actual ordered lexical bindings of the retained child code. -/
def principal : Cell K 2 C (neg (.conj .bot .bot)) :=
  .split (l := ⟨[5],[0]⟩) (r := ⟨[5],[1]⟩) () (Env.seed C)
def pcAction := playStep ops p principal (.nil _)
example : pcAction =
    .go (.exec (F := ⟨⟨[5],[0]⟩,pos .bot⟩ :: ⟨⟨[5],[1]⟩,pos .bot⟩ :: C)
      () (.cons (.neutral posRead) (.cons (.neutral posRead) (Env.seed C)))) := rfl

/-- The actual cut instruction delays its producer in a closure rather
than executing or duplicating it. -/
def cutInstr : Instr K 2 C := .cut .bot ⟨[8],[0]⟩ ⟨[8],[1]⟩ rfl () ()
example : exec cutInstr (Env.seed C) =
    .exec (F := ⟨⟨[8],[1]⟩,pos .bot⟩ :: C)
      () (.cons (.clos (r := ⟨[8],[0]⟩) () (Env.seed C)) (Env.seed C)) := rfl

#print axioms result
end InteractionFixture
