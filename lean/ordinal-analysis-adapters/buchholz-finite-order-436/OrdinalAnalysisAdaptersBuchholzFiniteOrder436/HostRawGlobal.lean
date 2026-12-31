import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostRawLinear
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RawAtomTransport
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.Code
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Classical

theorem paddedAtTrans (K : Codes) (n a b c : Nat) (h : paddedAt K n a b) (z : paddedAt K n b c) :
    paddedAt K n a c := by
  unfold paddedAt at h z ⊢
  by_cases ha:liveAt K n a <;> by_cases hb:liveAt K n b <;> by_cases hc:liveAt K n c <;>
    simp [ha,hb,hc] at h z ⊢
  · exact (rowLinear K n).trans a b c ha hb hc h z
  · omega

theorem paddedAtIrrefl (K : Codes) (n a : Nat) : ¬paddedAt K n a a := by
  unfold paddedAt
  by_cases h:liveAt K n a
  · simpa [h] using Window.lessAtIrrefl K n a
  · simp [h]

theorem paddedAtTotal (K : Codes) (n a b : Nat) : paddedAt K n a b∨a=b∨paddedAt K n b a := by
  unfold paddedAt
  by_cases ha:liveAt K n a <;> by_cases hb:liveAt K n b <;> simp [ha,hb]
  · exact (rowLinear K n).total a b ha hb
  · omega

theorem beforeGlobalTrans (K : Codes) (a b c : Nat) (h : before K a b) (z : before K b c) : before K a c := by
  let n:=max (max a b) c+1
  have ha:a < n:=by dsimp [n];omega
  have hb:b < n:=by dsimp [n];omega
  have hc:c < n:=by dsimp [n];omega
  exact (beforeAt K a c n ha hc).mpr (paddedAtTrans K n a b c ((beforeAt K a b n ha hb).mp h) ((beforeAt K b c n hb hc).mp z))

theorem beforeGlobalIrrefl (K : Codes) (a : Nat) : ¬before K a a := by
  intro h
  exact paddedAtIrrefl K (a+1) a ((beforeAt K a a (a+1) (by omega) (by omega)).mp h)

theorem beforeGlobalTotal (K : Codes) (a b : Nat) : before K a b∨a=b∨before K b a := by
  let n:=max a b+1
  have ha:a < n:=by dsimp [n];omega
  have hb:b < n:=by dsimp [n];omega
  rcases paddedAtTotal K n a b with lt|e|lt
  · exact .inl ((beforeAt K a b n ha hb).mpr lt)
  · exact .inr (.inl e)
  · exact .inr (.inr ((beforeAt K b a n hb ha).mpr lt))

theorem baseRowLinear (K : Codes) (n : Nat) : BaseLT basePR (row K n) where
  trans:=fun a b c h z=>(baseAt K n a c).mpr (paddedAtTrans K n a b c ((baseAt K n a b).mp h) ((baseAt K n b c).mp z))
  irrefl:=fun a h=>paddedAtIrrefl K n a ((baseAt K n a a).mp h)

theorem liftBaseHostExact (K : Codes) (p a b : Nat) :
    at3 (liftBase (finalPR K.rule)) p a b=1 ↔ before K a b := by
  unfold liftBase at3
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem baseGlobalLinear (K : Codes) (p : Nat) : BaseLT (liftBase (finalPR K.rule)) p where
  trans:=fun a b c h z=>(liftBaseHostExact K p a c).mpr (beforeGlobalTrans K a b c
    ((liftBaseHostExact K p a b).mp h) ((liftBaseHostExact K p b c).mp z))
  irrefl:=fun a h=>beforeGlobalIrrefl K a ((liftBaseHostExact K p a a).mp h)

theorem baseGlobalTotal (K : Codes) (p a b : Nat) :
    at3 (liftBase (finalPR K.rule)) p a b=1∨a=b∨at3 (liftBase (finalPR K.rule)) p b a=1 := by
  simpa only [liftBaseHostExact] using beforeGlobalTotal K a b

theorem liveSupportClosed {K : Codes} (bound : ∀ a t,support K a t→a < t)
    {n t a : Nat} (ht : liveAt K n t) (ha : support K a t) : liveAt K n a := by
  have tt:=liveBound K n t ht
  have aa:=bound a t ha
  have hbirth := (liveStable K t (t+1) n (by omega) (by omega)).mp ht
  have la := (liveStepNewExact K t).mp hbirth |>.2 a aa ha
  exact (liveStable K a t n aa (by omega)).mpr la

theorem supportBeforeGlobal {K : Codes} (bound : ∀ a t,support K a t→a < t)
    {t a : Nat} (ht : admitted K t) (ha : support K a t) : before K a t := by
  have aa:=bound a t ha
  have lt := (admittedBirth K t).mp ht
  have la := (liveStepNewExact K t).mp lt |>.2 a aa ha
  have no : ¬cutAt K t a := by
    intro h
    obtain ⟨b,hb,up,ab⟩:=(cutAtExact K t a).mp h
    obtain ⟨lb,_,lt'⟩:=(upperAtExact K t b).mp up
    have ab' := lt' a aa ha
    rcases ab with e|h
    · subst b;exact Window.lessAtIrrefl K t a ab'
    · exact Window.lessAtIrrefl K t a ((rowLinear K t).trans a b a la lb la ab' h)
  have hlt := (lessNewRight K t a aa la lt).mpr no
  exact (beforeAt K a t (t+1) (by omega) (by omega)).mpr (.inl ⟨(liveStepOld K t a aa).mpr la,lt,hlt⟩)

#print axioms beforeGlobalTrans
#print axioms baseGlobalLinear
#print axioms supportBeforeGlobal
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

