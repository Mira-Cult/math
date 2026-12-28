import GuardedSequentEditor.Draft.Root
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockLazyShellLocal (canonicalRoot Handle Origin)
open StockTheoryLeafEnvelope (Root Cursor)
open StockIndexedCutTree
open RichGentzen RichGentzen.Signed
namespace DraftRootFixture

def localCut : Pf := .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))
def original : Pf := .wkL .bot localCut
def sourceRoot : Root := ⟨Ctx.z2,original⟩
def input : Input 2 := ⟨by decide,sourceRoot,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩

example : input.suspended.first = some ([],⟨canonicalRoot sourceRoot input.sequent,input.handle⟩) := rfl
example : input.handle.source.path = [] := input.suspendedRoot.1
example : input.handle.source.cursor.proof = original := input.suspendedRoot.2.1
example : bracket (canonicalRoot sourceRoot input.sequent) = input.goal := input.suspendedRoot.2.2.2
def frame := canonicalRoot sourceRoot input.sequent
example : (readAt frame ⟨[],[1,0]⟩ (pos .bot) 0).isSome = true := by decide
example : (readAt frame ⟨[],[1,1]⟩ (pos .bot) 0).isSome = false := by decide
example : (readAt frame ⟨[],[1,1]⟩ (pos .bot) 1).isSome = true := by decide

def childCursor : Cursor := ⟨Ctx.z2,[0],[0],localCut,[]⟩
def childOrigin : Origin sourceRoot :=
  input.handle.source.kid 0 childCursor rfl ⟨[.bot],[.bot]⟩ (by decide)

example : childOrigin.path = [0] := rfl
example : StockTheoryLeafEnvelope.seek sourceRoot [0] = some childCursor :=
  childOrigin.original
example : childOrigin.cursor.proof = localCut := rfl

#print axioms childOrigin
end DraftRootFixture
