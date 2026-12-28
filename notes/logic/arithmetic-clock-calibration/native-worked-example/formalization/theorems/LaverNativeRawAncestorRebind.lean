import LaverNativeRawOriginAncestry
import LaverNativeEigenShell
import LaverNativeRawSymbolicPrepare
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem rootOriginAncestry {c p z} (h : compileRawRoot c p=some z) : AncestryOrigins z := by
  unfold compileRawRoot at h
  cases e : infer c p with
  | none=>simp [e] at h
  | some q=>
    cases g : compileRaw c p names (translate c q) (rootRefs c q) with
    | none=>simp [e,g,Bind.bind,Option.bind] at h
    | some a=>
      simp only [e,g,Bind.bind,Option.bind] at h
      split at h
      · cases h; exact ancestryOrigins_complete g
      · contradiction

/-- Actual original owner and its currently retained target subtree.
   The lexical/signed source frame and path are stable; only the current
   target payload can change via checked descendant edits. -/
structure LiveEigenSite (c : Ctx) (source : Pf) (C : Br) (z : RawBuilt) (root : CutTree) where
  owner : RawOrigin
  current : CutTree
  member : owner∈z.origins
  eigen : EigenSource owner.source
  sourceOK : getSource source owner.sourcePath=some owner.source
  targetOK : getCut root owner.targetPath=some current
  frameOK : frameAt C root owner.targetPath=some owner.frame
  shell : SameEigenShell owner.target current

theorem eigenOriginalShell {o : RawOrigin} (he : EigenSource o.source)
    (hA : AllROriginShape o) (hE : ExLOriginShape o) : SameEigenShell o.target o.target := by
  generalize e : o.source=src at he
  cases src <;> simp [EigenSource] at he
  case allR s a ctx p=>
    rw [AllROriginShape,e] at hA
    obtain ⟨B,j,ch,H⟩ := hA
    rw [H]; exact .allR
  case exL s a ctx p=>
    rw [ExLOriginShape,e] at hE
    obtain ⟨Q,B,j,ch,H⟩ := hE
    rw [H]; exact .exL

/-- Initialize one original live occurrence before any target edits. -/
def liveFromOriginal {c p C z} (S : RawSymbolicSite c p C z) (he : EigenSource S.o.source)
    (hA : AllROriginShape S.o) (hE : ExLOriginShape S.o) : LiveEigenSite c p C z z.tree :=
  ⟨S.o,S.o.target,S.member,he,S.sourceOK,S.targetOK,S.frameOK,eigenOriginalShell he hA hE⟩

theorem freshShell_current {s B j p q} (h : SameEigenShell (.fresh s B j p) q) : ∃ child, q=.fresh s B j child := by
  cases h; exact ⟨_,rfl⟩
theorem exLShell_current {Q s B j p q} (h : SameEigenShell (.notT Q (.fresh s B j p)) q) : ∃ child, q=.notT Q (.fresh s B j child) := by
  cases h; exact ⟨_,rfl⟩

/-- A genuine proper descendant target edit rebinds the original
   eigenvariable owner to the edited current ancestor subtree. The
   protected source rule shell and exact inherited signed frame persist.
   No equality to the old target payload is assumed. -/
theorem rebindAncestor {c p C z root out replacement descendant} (hA : AncestryOrigins z)
    (A : LiveEigenSite c p C z root) (b : RawOrigin) (hb : b∈z.origins)
    {tail : List Nat} (hsrc : b.sourcePath=A.owner.sourcePath++tail) (hne : tail≠[])
    (hdesc : getCut root b.targetPath=some descendant)
    (hpatch : patchCut root b.targetPath replacement=some out)
    (allR : AllROriginShape A.owner) (exL : ExLOriginShape A.owner) :
    ∃ (delta : List Nat), ∃ (B : LiveEigenSite c p C z out),
      b.targetPath=A.owner.targetPath++delta ∧ B.owner=A.owner ∧
      patchCut A.current delta replacement=some B.current := by
  obtain ⟨delta,hd,hlen⟩ := hA A.owner A.member b hb tail hsrc
  have hdepth := hlen hne
  have hlocal : getCut A.current delta=some descendant := by
    rw [hd,getCut_append A.targetOK] at hdesc; exact hdesc
  obtain ⟨new,hnew⟩ := patch_exists (q:=replacement) hlocal
  have hglobal : patchCut root (A.owner.targetPath++delta) replacement=some out := by rwa [←hd]
  have hreb := patch_ancestor_rebind A.targetOK hnew hglobal C
  have hframe := hreb.2.trans A.frameOK
  have Hshell : SameEigenShell A.current new := by
    have he := A.eigen
    generalize e : A.owner.source=src at he
    cases src <;> simp [EigenSource] at he
    case allR s a ctx p=>
      rw [AllROriginShape,e] at allR
      obtain ⟨B,j,ch,H⟩ := allR
      have Hsh:=A.shell
      rw [H] at Hsh
      obtain ⟨cur,hcur⟩ := freshShell_current Hsh
      rw [hcur] at hnew ⊢
      rw [e,eigenDepth] at hdepth
      exact patch_fresh_shell hdepth hnew
    case exL s a ctx p=>
      rw [ExLOriginShape,e] at exL
      obtain ⟨Q,B,j,ch,H⟩ := exL
      have Hsh := A.shell
      rw [H] at Hsh
      obtain ⟨cur,hcur⟩ := exLShell_current Hsh
      rw [hcur] at hnew ⊢
      rw [e,eigenDepth] at hdepth
      exact patch_exL_shell hdepth hnew
  exact ⟨delta,⟨A.owner,new,A.member,A.eigen,A.sourceOK,hreb.1,hframe,A.shell.trans Hshell⟩,hd,rfl,hnew⟩

#print axioms rebindAncestor
end LaverNestedTheoryKernel
