import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardSealFacts
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem wireFunctionStart {op : ParameterFreeReaders.Op} {A : Form} (w : WireShape A) (dir : Bool)
    (t : Term) (e : List Value) :
    QuietPath op (.eval (.app (wireRawDir w dir) t) e .done)
      (.eval t e (.fn (.lam (bodyRaw (wireRawDir w dir)) e) .done)) := by
  rw [wireDirLambda]
  exact .step rfl (.step rfl (.step rfl (.refl _)))

theorem sealAfterFirst {m d : Nat} {op : ParameterFreeReaders.Op}
    (q : Plan) (h : q.valid m d) (F b D : Form) (hb : b.fits 1) (hd : D.fits q.depth)
    (hF : F.fits q.depth)
    (extract : ∀ {x : Cell} {v : Value} {Q : SlotBank},Related m d op F q.depth Q x v→
      ∀ T,Stable T→∀ w,LocalSim m d op (Related m d op b (q.depth+1) (extendSlots T Q))
        (.run x [.opening]) (openCall v w))
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (f : Cell) (v : Value)
    (hf : Related m d op F q.depth Q f v) (height : Nat) (hw : b.wire.height≤height) :
    LocalSim m d op (Related m d op (Form.plug D b) q.depth Q)
      (.run f [.unseal,.wire ⟨height,b.wire,hw⟩ 0 false])
      (.eval (rawTick (.app (wireRawDir (markedShape D b) false)
        (.app (.spec (.app (padRaw F) (.var 0))) (defaultVal D q.depth hd _ (canonicalDefaults h)).term.weaken))) (v::e) .done) := by
  let ep := v::e
  let term := (defaultVal D q.depth hd _ (canonicalDefaults h)).term.weaken
  let opened := Term.app (.spec (.app (padRaw F) (.var 0))) term
  let wa := markedShape D b
  let wg : Value := .lam (bodyRaw (wireRawDir wa false)) ep
  apply localPay (relatedStable m d op (Form.plug D b) q.depth Q stable)
  intro a ha
  have hwrap := relatedWrap hF stable hf ep
  let T := Related m d op D q.depth Q
  have hT := relatedStable m d op D q.depth Q stable
  obtain ⟨w,hwq⟩:=defaultInEnv h op Q xs e hp D hd v
  have hlocal := extract hwrap T hT w
  have hopen : LocalSim m d op (Related m d op b (q.depth+1) (extendSlots T Q))
      (.run (wrap d f) [.opening]) (.eval opened ep .done) :=
    openingLocal F v w e term hwq hlocal
  have hwire (p : Cell) (qv : Value) (hp : Related m d op b (q.depth+1) (extendSlots T Q) p qv) :
    LocalSim m d op (Related m d op (Form.plug D b) q.depth Q)
      (.run p [.wire ⟨height,b.wire,hw⟩ 0 false]) (.call wg qv .done) :=
    (markedWireBoth m d op b D q.depth q.depth (extendSlots T Q) Q hb hd rfl
      (stableExtend hT stable) stable height hw).1 p qv ep hp
  change LocalSim m d op (Related m d op (Form.plug D b) q.depth Q)
    (appendPhysical (.run (wrap d f) [.opening]) [.wire ⟨height,b.wire,hw⟩ 0 false])
    (.eval (.app (wireRawDir wa false) opened) ep .done)
  exact LocalSim.quiet (wireFunctionStart wa false opened ep)
    (localThenCall wg (by simp [localState,localOp]) hopen _ hwire)

theorem sealChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) (F b D : Form) (hF : (q.child F).valid m d)
    (hd : D.fits q.depth) (he : q.goal=Form.plug D b) (body : F.body=some b) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (x : Cell) (height : Nat) (hw : b.wire.height≤height) :
    LocalSim m d op (Related m d op q.goal q.depth Q)
      (.run x [.build (q.child F) xs,.unseal,.wire ⟨height,b.wire,hw⟩ 0 false])
      (.eval (sealBranchDir h rec F D).term e .done) := by
  let fterm := (rec (q.child F) hF).term
  let dd := defaultVal D q.depth hd _ (canonicalDefaults h)
  have hfirst := sound (q.child F) hF (by simp [Plan.child]; omega) Q stable xs e hp x
  have hfit : F.fits q.depth := validFits hF
  have hb : b.fits 1 := by
    cases F <;> simp [Form.body] at body
    · subst b; exact hfit
    · subst b; exact ((Bool.and_eq_true _ _).mp hfit).1
  have hextract : ∀ {x : Cell} {v : Value} {P : SlotBank},Related m d op F q.depth P x v→
      ∀ T,Stable T→∀ w,LocalSim m d op (Related m d op b (q.depth+1) (extendSlots T P))
        (.run x [.opening]) (openCall v w) := by
    cases F <;> simp [Form.body] at body
    · subst b; exact id
    · subst b; exact id
  have hraw : (sealBranchDir h rec F D).term=sealRaw F b D fterm dd.term := by
    unfold sealBranchDir
    rw [dite_eq_left hd,dite_eq_left hF]
    cases F <;> simp [Form.body] at body
    · subst b
      rename_i b'
      change (if ee : q.goal=Form.plug D b' then
        castType (congrArg valueType ee.symm) (sealClosedDir b' D q.depth hb hd (ee ▸ validFits h) (rec (q.child (.closed b')) hF) dd)
        else fallback h).term=_
      erw [dite_eq_left he]
      erw [castTypeTerm,sealClosedRaw]
    · subst b
      rename_i b'
      have hp' := ((Bool.and_eq_true _ _).mp hfit).2
      change (if ee : q.goal=Form.plug D b' then
        castType (congrArg valueType ee.symm) (sealFoldDir b' D q.depth hb hp' hd (ee ▸ validFits h) (rec (q.child (.fold b')) hF) dd)
        else fallback h).term=_
      erw [dite_eq_left he]
      erw [castTypeTerm,sealFoldRaw]
  rw [hraw,he]
  change LocalSim m d op _ (appendPhysical (.run x [.build (q.child F) xs]) [.unseal,.wire ⟨height,b.wire,hw⟩ 0 false]) (.eval (rawLet fterm _) e .done)
  apply localLet (by simp [localState,localOp]) hfirst
  intro f v hv
  exact sealAfterFirst q h F b D hb hd hfit hextract Q stable xs e hp f v hv height hw

#print axioms sealChild
end Aperture.Graded.Port.DirectReader
