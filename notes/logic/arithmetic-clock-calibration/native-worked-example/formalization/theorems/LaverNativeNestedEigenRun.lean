import LaverNativeNestedEigenSource
import LaverNativeLiveEigenCompile
import LaverNativeRawCutCountPatch
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed LaverNativeFixedInduction
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def nestedEigenFrame := translate nestedEigenCtx nestedEigenSeq

def nestedEigenCut : Pf := .cut nestedEigenMember (.wkR nestedEigenMember (.id nestedEigenMember)) (.wkL nestedEigenMember (.id nestedEigenMember))
theorem nestedEigenCutLocated : getSource nestedEigenSource [0,0,0,0]=some nestedEigenCut := by decide

structure NestedEigenRun (z : RawBuilt) where
  inner : RawSymbolicSite nestedEigenCtx nestedEigenSource nestedEigenFrame z
  innerCompiled : compileSymbolicSite inner.o inner.member=some inner
  innerPath : inner.o.sourcePath=[0,0]
  mid : CutTree
  firstPatch : patchCut z.tree inner.o.targetPath inner.replacement=some mid
  midChecked : mid.check 2 nestedEigenFrame=true
  before : LiveEigenSite nestedEigenCtx nestedEigenSource nestedEigenFrame z z.tree
  after : LiveEigenSite nestedEigenCtx nestedEigenSource nestedEigenFrame z mid
  outerPath : before.owner.sourcePath=[]
  ownerStable : after.owner=before.owner
  changed : after.current≠before.current
  currentDelta : List Nat
  descendantPath : inner.o.targetPath=before.owner.targetPath++currentDelta
  currentEdit : patchCut before.current currentDelta inner.replacement=some after.current
  outer : RawSymbolicSite nestedEigenCtx nestedEigenSource nestedEigenFrame after.localRaw
  outerCompiled : compileLiveEigen after=some outer
  outerView : outer.o=after.view
  out : CutTree
  secondPatch : patchCut mid outer.o.targetPath outer.replacement=some out
  outChecked : out.check 2 nestedEigenFrame=true
  outCF : targetCuts out=0

/-- Actual nested higher-sort allR with an inner existential-left whose
   consumer contains a genuine Stock cut. The inner request is compiled
   and edited first. The second request compiles the changed CURRENT
   ancestor subtree under the same original source owner, not stale
   original source target and not a fresh full raw compiler invocation. -/
theorem nestedEigenRun_exists {z : RawBuilt} (hz : compileRawRoot nestedEigenCtx nestedEigenSource=some z) : Nonempty (NestedEigenRun z) := by
  obtain ⟨v,hv,hcheck,_,_,hcuts⟩ := compileRawRoot_checked hz
  rw [nestedEigenAccepted] at hv; cases hv
  obtain ⟨a,ha,hap,has,hat,haf⟩ := rawOriginAt hz nestedEigenAccepted [] (by decide)
  obtain ⟨b,hb,hbp,hbs,hbt,hbf⟩ := rawOriginAt hz nestedEigenAccepted [0,0] (by decide)
  obtain ⟨d,hd,hdp,hds,hdt,hdf⟩ := rawOriginAt hz nestedEigenAccepted [0,0,0,0] (by decide)
  have hAs : a.source=nestedEigenSource := (Option.some.inj (nestedEigenTwoSites.1.symm.trans has)).symm
  have hBs : b.source=nestedEigenInner := (Option.some.inj (nestedEigenTwoSites.2.symm.trans hbs)).symm
  have hDs : d.source=nestedEigenCut := (Option.some.inj (nestedEigenCutLocated.symm.trans hds)).symm
  have hAe : EigenSource a.source := by rw [hAs]; trivial
  have hBe : EigenSource b.source := by rw [hBs]; trivial
  have allR := rawRoot_allR hz
  have exL := rawRoot_exL hz
  have anc := rootOriginAncestry hz
  have dcut:=rootCutOrigins hz d hd
  rw [CutOriginShape,hDs] at dcut
  obtain ⟨L,R,hD⟩ := dcut
  have dsp : d.sourcePath=b.sourcePath++[0,0] := by rw [hdp,hbp]; rfl
  obtain ⟨tail,hTail,_⟩ := anc b hb d hd [0,0] dsp
  have hDloc : getCut b.target tail=some (.cut (form d.χ nestedEigenMember) L R) := by
    rw [hTail,getCut_append hbt,hD] at hdt; exact hdt
  have hpositive := cutLocation_positive hDloc
  obtain ⟨S,hS,hSo⟩ := compileSymbolicSite_some (by decide : 1<nestedEigenCtx.length) hz nestedEigenAccepted b hb hBe
  obtain ⟨mid,hpatch⟩ := patch_exists (q:=S.replacement) S.targetOK
  have hmid := patch_checked hcheck S.frameOK S.localOK hpatch
  let A : LiveEigenSite nestedEigenCtx nestedEigenSource nestedEigenFrame z z.tree :=
    ⟨a,a.target,ha,hAe,by rwa [hap],hat,haf,eigenOriginalShell hAe (allR a ha) (exL a ha)⟩
  have hsrc : b.sourcePath=A.owner.sourcePath++[0,0] := by change b.sourcePath=a.sourcePath++_; rw [hbp,hap]; rfl
  have hp' : patchCut z.tree b.targetPath S.replacement=some mid := by rw [←hSo]; exact hpatch
  obtain ⟨delta,B,hdelta,howner,hcur⟩ := rebindAncestor anc A b hb hsrc (by decide) hbt hp' (allR a ha) (exL a ha)
  have hchanged : B.current≠A.current := by
    intro he
    have hnew := (patch_at_same hcur nestedEigenFrame).1
    rw [he] at hnew
    have hold : getCut A.current delta=some b.target := by
      rw [hdelta,getCut_append A.targetOK] at hbt; exact hbt
    have hn : S.replacement=b.target := Option.some.inj (hnew.symm.trans hold)
    rw [←hn,S.cutFree] at hpositive
    omega
  have hsrt:=translate_typed (by decide : 1<nestedEigenCtx.length) nestedEigenAccepted
  obtain ⟨T,hT,hTo⟩ := compileLiveEigen_some B hmid hsrt
    (by rw [howner]; exact allR a ha) (by rw [howner]; exact exL a ha)
  obtain ⟨out,houtpatch⟩ := patch_exists (q:=T.replacement) T.targetOK
  have hout:=patch_checked hmid T.frameOK T.localOK houtpatch
  have hmc := patch_cutCount S.targetOK hpatch
  have hmc' : targetCuts mid=0 := by rw [hSo,S.cutFree,hcuts,nestedEigenOneCut] at hmc; omega
  have hoc := patch_cutCount T.targetOK houtpatch
  change targetCuts out+targetCuts T.o.target=targetCuts mid+targetCuts T.replacement at hoc
  rw [hmc',T.cutFree] at hoc
  have hcf : targetCuts out=0 := by omega
  exact ⟨⟨S,by simpa [nestedEigenFrame,hSo] using hS,by rw [hSo,hbp],mid,hpatch,hmid,A,B,hap,howner,hchanged,delta,
    by rw [hSo]; exact hdelta,hcur,T,hT,hTo,out,houtpatch,hout,hcf⟩⟩

#print axioms nestedEigenRun_exists
end LaverNestedTheoryKernel
