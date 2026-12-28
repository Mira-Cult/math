import GuardedSequentEditor.Automation.RouteMetadata
import GuardedSequentEditor.Draft.Root
set_option autoImplicit false
namespace RouteMetadataFixture
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Cursor Root move)
open GuardedSequentEditor.Automation.Route

def eqBody : Fm := .eq .nat (.var .nat 0) (.var .nat 0)
def binderInput : Input 2 := Input.closedInput (by decide) (.all .nat eqBody)
  (.allR .nat eqBody ⟨[],[]⟩ (.eqRefl .nat (.var .nat 0))) (by decide)
def existentialInput : Input 2 := ⟨by decide,⟨Ctx.z2,.exL .nat .bot ⟨[],[]⟩ .botL⟩,
  rfl,⟨[.ex .nat .bot],[]⟩,by decide⟩
def cutInput : Input 2 := ⟨by decide,⟨Ctx.z2,.cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))⟩,
  rfl,⟨[.bot],[.bot]⟩,by decide⟩
def idInput : Input 2 := ⟨by decide,⟨Ctx.z2,.id .bot⟩,rfl,⟨[.bot],[.bot]⟩,by decide⟩

def actual (i : Input 2) (arm : Nat) :=
  issue (fun _ => infer i.handle.source.cursor.ctx i.handle.source.cursor.proof) i.handle.source.cursor arm

-- High-level arm argument alone generates exact scope, source/target
-- address and binder length. No caller-supplied child/cursor/context.
def allPort := actual binderInput 0
def exPort := actual existentialInput 0
def cutRight := actual cutInput 1

example : allPort.map (fun r => r.next.ctx) = some (Ctx.z2.push .nat) := rfl
example : allPort.map (fun r => r.next.proof) = some (.eqRefl .nat (.var .nat 0)) := rfl
example : allPort.map (fun r => r.next.targetPath) = some [0,0,0,0,0] := rfl
example : allPort.map (fun r => r.next.binders.length) = some 1 := rfl
example : exPort.map (fun r => r.next.ctx) = some (Ctx.z2.push .nat) := rfl
example : exPort.map (fun r => r.next.proof) = some .botL := rfl
example : exPort.map (fun r => r.next.binders.length) = some 1 := rfl
example : exPort.map (fun r => r.next.targetPath) = some [0,0,0,0,0] := rfl
example : cutRight.map (fun r => r.next.sourcePath) = some [1] := rfl
example : cutRight.map (fun r => r.next.targetPath) = some [1,0] := rfl
example : cutRight.map (fun r => r.next.binders.length) = some 0 := rfl
example : cutRight.map (fun r => r.next.ctx) = some Ctx.z2 := rfl
example : (actual idInput 0).isNone = true := rfl
example : (actual cutInput 2).isNone = true := rfl

-- Actual cached-header policy: ordinary source step is available without
-- a header; both actual eigen-opening cases require the header.
example : (issue (fun _ => none) cutInput.handle.source.cursor 1).isSome = true := rfl
example : (issue (fun _ => none) binderInput.handle.source.cursor 0).isNone = true := rfl
example : (issue (fun _ => none) existentialInput.handle.source.cursor 0).isNone = true := rfl

-- The exact original theorem-shaped transport conclusion for any issued
-- route; the proof body contains no original Pf constructor enumeration.
theorem anyRouteScoped {c d : Cursor} {arm : Nat} (h : move c arm = some d) :
    StockIndexedSourceScopedRoute.scopedChild (c.ctx,c.proof) arm = some (d.ctx,d.proof) :=
  moveWithScopedVia h

theorem anyRouteBinder {c d : Cursor} {arm : Nat} (h : move c arm = some d) :
    d.binders.length = c.binders.length + sourceEigen c.proof :=
  binderCountVia h

#print axioms anyRouteScoped
#print axioms anyRouteBinder
end RouteMetadataFixture
