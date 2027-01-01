import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildBind
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem bindClosedChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) {b : Form} (he : q.goal=.closed b)
    (hc : (q.enter b).valid m d) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) :
    LocalSim m d op (Related m d op q.goal q.depth Q) (.run (wrap d (.clos (q.enter b) xs)) [])
      (.eval (bindBranch h rec).term e .done) := by
  have hb : b.fits 1 := show (Form.closed b).fits q.depth from he ▸ validFits h
  let body := invoke (rec (q.enter b) hc) (contextPF hc) (raisedCapture h b)
  have hraw : (bindBranch h rec).term=.app (padRaw (.closed b)) (.gen (.lam (rawTick body.term))) := by
    unfold bindBranch
    split
    · simp_all
    · rename_i b' eq
      have hh : b'=b := Form.closed.inj (eq.symm.trans he)
      subst b'
      rw [dite_eq_left hc]
      erw [castTypeTerm,bindClosedRaw]
    · simp_all
    · rename_i _ no _
      exact False.elim (no b he)
  rw [hraw,he]
  apply localPadPoly
  apply relatedWrap (show (Form.closed b).fits q.depth from hb) stable
  intro T hT w
  apply LocalSim.quiet (closureOpenStart op body.term e w)
  apply localPay (relatedStable m d op b (q.depth+1) (extendSlots T Q) (stableExtend hT stable))
  intro digit hd
  obtain ⟨us,hu,hua⟩:=raisedCaptureSound h op Q T w stable hT b xs e hp
  have hs := sound (q.enter b) hc (by simp [Plan.enter]; omega) (extendSlots T Q)
    (stableExtend hT stable) _ us hu (.clos (q.enter b) xs)
  exact invokeLocal _ _ _ us hua (relatedStable m d op b (q.depth+1) (extendSlots T Q) (stableExtend hT stable)) hs

theorem bindFoldChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) {b : Form} (he : q.goal=.fold b)
    (hc : (q.store b).valid m d) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) :
    LocalSim m d op (Related m d op q.goal q.depth Q) (.run (wrap d (.clos (q.store b) xs)) [])
      (.eval (bindBranch h rec).term e .done) := by
  have hb : (Form.fold b).fits q.depth := he ▸ validFits h
  let body := invoke (rec (q.store b) hc) (contextPF hc) (frozenCapture h b)
  have hraw : (bindBranch h rec).term=.app (padRaw (.fold b)) (.gen (.lam (rawTick body.term))) := by
    unfold bindBranch
    split
    · simp_all
    · simp_all
    · rename_i b' eq
      have hh : b'=b := Form.fold.inj (eq.symm.trans he)
      subst b'
      rw [dite_eq_left hc]
      erw [castTypeTerm,bindFoldRaw]
    · rename_i _ _ no
      exact False.elim (no b he)
  rw [hraw,he]
  apply localPadPoly
  apply relatedWrap hb stable
  intro T hT w
  apply LocalSim.quiet (closureOpenStart op body.term e w)
  apply localPay (relatedStable m d op b (q.depth+1) (extendSlots T Q) (stableExtend hT stable))
  intro digit hd
  obtain ⟨us,hu,hua⟩:=frozenCaptureSound h op Q T w stable hT b xs e hp
  have hs := sound (q.store b) hc (by simp [Plan.store]; omega) (extendSlots T Q)
    (stableExtend hT stable) _ us hu (.clos (q.store b) xs)
  exact invokeLocal _ _ _ us hua (relatedStable m d op b (q.depth+1) (extendSlots T Q) (stableExtend hT stable)) hs

#print axioms bindClosedChild
#print axioms bindFoldChild
end Aperture.Graded.Port.DirectReader
