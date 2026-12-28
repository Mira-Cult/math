import LaverNativeRawAncestorRebind
import LaverNativeRawSymbolicLocal
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
open LaverNativeDirectJob LaverNativeDirectCode
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- A selected local view of the current root. Only target changes from
   the immutable owner. This singleton view is NOT claimed to be a new
   full raw compiler result or an audited complete origin map. -/
def LiveEigenSite.view {c p C z root} (A : LiveEigenSite c p C z root) : RawOrigin := {A.owner with target:=A.current}
def LiveEigenSite.localRaw {c p C z root} (A : LiveEigenSite c p C z root) : RawBuilt := ⟨root,[A.view]⟩

def compileLiveEigen {c p C z root} (A : LiveEigenSite c p C z root) : Option (RawSymbolicSite c p C A.localRaw) :=
  compileSymbolicSite (c:=c) (p:=p) (C:=C) A.view List.mem_cons_self

theorem liveAllRShape {c p C z root} (A : LiveEigenSite c p C z root) (h : AllROriginShape A.owner) : AllROriginShape A.view := by
  unfold AllROriginShape
  change (match A.owner.source with | .allR s _ _ _ => ∃ B j child,A.current=.fresh s.level B j child | _=>True)
  generalize e : A.owner.source=src
  cases src <;> try trivial
  case allR s a ctx p=>
    rw [AllROriginShape,e] at h
    obtain ⟨B,j,ch,H⟩ := h
    have hs:=A.shell
    rw [H] at hs
    obtain ⟨child,hchild⟩ := freshShell_current hs
    exact ⟨B,j,child,hchild⟩

theorem liveExLShape {c p C z root} (A : LiveEigenSite c p C z root) (h : ExLOriginShape A.owner) : ExLOriginShape A.view := by
  unfold ExLOriginShape
  change (match A.owner.source with | .exL s _ _ _ => ∃ Q B j child,A.current=.notT Q (.fresh s.level B j child) | _=>True)
  generalize e : A.owner.source=src
  cases src <;> try trivial
  case exL s a ctx p=>
    rw [ExLOriginShape,e] at h
    obtain ⟨Q,B,j,ch,H⟩ := h
    have hs:=A.shell
    rw [H] at hs
    obtain ⟨child,hchild⟩ := exLShell_current hs
    exact ⟨Q,B,j,child,hchild⟩

/-- Executable subsequent activation observes the actual rebound child.
   Original owner/epoch/path is retained through the local view, while
   compiler receives current target bytes and current signed frame. -/
theorem compileLiveEigen_some {c p C z root} (A : LiveEigenSite c p C z root)
    (h : root.check c.length C=true) (hs : Sorted c.length C)
    (allR : AllROriginShape A.owner) (exL : ExLOriginShape A.owner) :
    ∃ S, compileLiveEigen A=some S ∧ S.o=A.view := by
  have hc:=locatedCut_checked h A.targetOK A.frameOK
  have hsorted:=located_sorted h hs A.targetOK A.frameOK
  exact compileSymbolicSite_local (c:=c) (p:=p) (C:=C) (z:=A.localRaw) A.view List.mem_cons_self
    A.sourceOK A.targetOK A.frameOK hc hsorted A.eigen (liveAllRShape A allR) (liveExLShape A exL)

#print axioms compileLiveEigen_some
end LaverNestedTheoryKernel
