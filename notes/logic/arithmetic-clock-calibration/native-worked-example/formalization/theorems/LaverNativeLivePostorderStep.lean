import LaverNativeLivePostorderCheck
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure LiveStepResult {c p C z root} (S : LiveEigenSite c p C z root) where
  site : RawSymbolicSite c p C S.localRaw
  out : CutTree
  later : List (LiveEigenSite c p C z out)

/-- One actual finite selected-site transition. The next closure is
   compiled using current retained bytes, patches the current root at
   original owner path, then rebinds every remaining original owner. -/
def liveStep {c p C z root} (S : LiveEigenSite c p C z root)
    (xs : List (LiveEigenSite c p C z root)) : Option (LiveStepResult S) := do
  let T ← compileLiveEigen S
  let out ← patchCut root S.owner.targetPath T.replacement
  let ys ← rebindLiveBank xs out
  pure ⟨T,out,ys⟩

def LiveStepResult.recordQuote {c p C z root} {S : LiveEigenSite c p C z root} (R : LiveStepResult S) : Nat :=
  patchQuote root S.current R.site.replacement

def LiveStepResult.price {c p C z root} {S : LiveEigenSite c p C z root} (R : LiveStepResult S) : Nat :=
  R.site.commands+R.recordQuote

/-- Local exact step acceptance, keeping source owner and current old
   target distinct. Quote uses current root and selected local output
   certificate size; root itself is never recompiled. -/
theorem liveStep_complete {c p C z root} (anc : AncestryOrigins z) (sep : SeparateOrigins z)
    (allR : AllROriginGood z) (exL : ExLOriginGood z) (S : LiveEigenSite c p C z root)
    (xs : List (LiveEigenSite c p C z root)) (ord : ∀ A∈xs, FutureOwner S.owner A.owner)
    (hroot : root.check c.length C=true) (hsort : Sorted c.length C) (epoch : Nat) :
    ∃ R, liveStep S xs=some R ∧ R.site.o=S.view ∧
      R.out.check c.length C=true ∧ R.later.map LiveEigenSite.owner=xs.map LiveEigenSite.owner ∧
      R.recordQuote=cutRecords R.out+1 ∧
      theoryEdit p c.length C ⟨root,epoch,R.recordQuote⟩ (R.site.ticket epoch)=some ⟨R.out,epoch+1,0⟩ := by
  obtain ⟨T,hT,hview⟩ := compileLiveEigen_some S hroot hsort (allR S.owner S.member) (exL S.owner S.member)
  obtain ⟨out,hp⟩ := patch_exists (q:=T.replacement) S.targetOK
  obtain ⟨ys,hy,hm⟩ := rebindLiveBank_some anc sep allR exL S xs ord hp
  let R : LiveStepResult S := ⟨T,out,ys⟩
  have hp' : patchCut root T.o.targetPath T.replacement=some out := by rw [hview]; exact hp
  have hcheck : out.check c.length C=true := patch_checked hroot T.frameOK T.localOK hp'
  have hc : R.recordQuote=cutRecords out+1 := patchQuote_exact S.targetOK hp
  have hq : cutRecords out+1≤R.recordQuote := Nat.le_of_eq hc.symm
  have move := theoryEdit_complete (st:=⟨root,epoch,R.recordQuote⟩) (t:=T.ticket epoch)
    rfl T.sourceOK T.targetOK T.frameOK T.localOK hp' hq
  rw [hc,Nat.sub_self] at move
  refine ⟨R,?_,hview,hcheck,hm,hc,?_⟩
  · simp [liveStep,hT,hp,hy,R,Bind.bind,Option.bind]
  · simpa only [R,hc] using move

#print axioms liveStep_complete
end LaverNestedTheoryKernel
