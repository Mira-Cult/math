import GuardedSequentEditor.Draft.Context
set_option autoImplicit false
namespace DraftFixture
open RichGentzen RichGentzen.Signed StockIndexedCutTree StockSponsor.Live
open StockIndexedCutTree.Smoke (old shadow goal child atom)

def C : Frame := [⟨old,pos atom⟩,⟨goal,neg (.conj atom atom)⟩]
def L : Frame := ⟨child,neg atom⟩ :: C
def R : Frame := ⟨shadow,neg atom⟩ :: C
def leftClose : Close 2 L := .identity (r := old) (l := child) ⟨1,rfl⟩ ⟨0,rfl⟩
def rightClose : Close 2 R := .identity (r := old) (l := shadow) ⟨1,rfl⟩ ⟨0,rfl⟩
def H : Frame → Type := Close 2
def root : Draft 2 H C := .fork (.andF atom atom child shadow (r:=goal) ⟨1,rfl⟩) (.port leftClose) (.port rightClose)
def fill {D : Frame} (h : H D) : Draft 2 H D := .leaf h
def firstEdit := root.put fill [false]
def secondEdit := firstEdit.put fill [true]

example : root.first = some ([false], ⟨L,leftClose⟩) := rfl
example : root.localAt [true] = some ⟨R,rightClose⟩ := rfl
example : firstEdit.first = some ([true],⟨R,rightClose⟩) := rfl
example : firstEdit.localAt [false] = none := rfl
example : firstEdit.used [false] := by trivial
example : secondEdit.used [false] := Draft.stable fill firstEdit [true] [false] (by trivial)
example : secondEdit.todo = [] := rfl

def Allowed {D : Frame} (h : H D) (p : Draft 2 H D) : Prop := p = .leaf h
example : Contextual 2 H @Allowed root [false] ⟨L,leftClose⟩ firstEdit :=
  Draft.location fill @Allowed (fun _ => rfl) root [false] rfl

def printed : {t : Tree // t.check 2 (bracket C) = true} :=
  secondEdit.finish (well_iff.mp (by decide)) rfl
example : printed.val.check 2 (bracket C) = true := printed.property

#print axioms printed
end DraftFixture
