import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardSealFacts
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def replayRaw (F b : Form) (f dd : Term) : Term :=
  rawLet f (rawTick (rawLet (.app (.spec (.app (padRaw F) (.var 0))) dd.weaken)
    (rawTick (.app (padRaw b) (.var 0)))))

theorem replayOpenedRaw {Γ : List Ty} (b : Form) (z : Nat) (hz : 0<z)
    (hb : b.fits 1) (hp : b.fits z) (F : Form) (hf : F.fits z)
    (eq : valueType F=.all (.arr X (valueType b)))
    (f : Checked Γ (valueType F)) (dd : Checked Γ X) :
    (replayOpened b z hz hb hp F hf eq f dd).term=replayRaw F b f.term dd.term := by
  unfold replayOpened replayRaw
  simp only [Checked.letIn,Checked.app,Checked.lam,Checked.tick,Checked.weaken,Checked.draw,
    Checked.appendEnv,Checked.top,Checked.var,rawLet,rawTick]
  erw [castTypeTerm,openingTermRaw,castTypeTerm]
  change rawLet f.term (rawTick (rawLet (.app (.spec (.app (pad F z hf).term (.var 0))) dd.term.weaken)
    (rawTick (.app (pad b z hp).term (.var 0)))))=_
  rw [padRawExact,padRawExact]
  rfl

theorem replayAfterFirst {m d : Nat} {op : ParameterFreeReaders.Op}
    (q : Plan) (h : q.valid m d) (F b : Form) (hb : b.fits 1) (hF : F.fits q.depth) (hz : 0<q.depth)
    (extract : ∀ {x : Cell} {v : Value} {Q : SlotBank},Related m d op F q.depth Q x v→
      ∀ T,Stable T→∀ w,LocalSim m d op (Related m d op b (q.depth+1) (extendSlots T Q))
        (.run x [.opening]) (openCall v w))
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (f : Cell) (v : Value)
    (hf : Related m d op F q.depth Q f v) :
    LocalSim m d op (Related m d op b q.depth Q)
      (.run f [.unseal,.transport d (gap 1) true])
      (.eval (rawTick (rawLet (.app (.spec (.app (padRaw F) (.var 0))) (canonicalDefaults h ⟨0,hz⟩).term.weaken)
        (rawTick (.app (padRaw b) (.var 0))))) (v::e) .done) := by
  let ep := v::e
  let term := (canonicalDefaults h ⟨0,hz⟩).term.weaken
  let opened := Term.app (.spec (.app (padRaw F) (.var 0))) term
  let ret := rawTick (.app (padRaw b) (.var 0))
  apply localPay (relatedStable m d op b q.depth Q stable)
  intro a ha
  have hwrap := relatedWrap hF stable hf ep
  obtain ⟨u,hu⟩:=canonicalDefaultQuiet h op Q xs e hp ⟨0,hz⟩
  obtain ⟨w,hw⟩:=quietWeaken hu v
  have hlocal := extract hwrap (Q 0) (stable 0) w
  have hopen : LocalSim m d op (Related m d op b (q.depth+1) (extendSlots (Q 0) Q))
      (.run (wrap d f) [.opening]) (.eval opened ep .done) :=
    openingLocal F v w e term hw hlocal
  have hguard : GuardShape b b (q.depth+1) q.depth (extendSlots (Q 0) Q) Q (gap 1) true :=
    guardSame b 1 (q.depth+1) q.depth (extendSlots (Q 0) Q) Q (gap 1) true hb
      (gapGround 1 q.depth hz).flip (by
        intro i hi
        have e : i=0:=by omega
        subst i
        exact ⟨(gapSlot 1 0 (by decide)).flip,rfl⟩)
  have hafter (p : Cell) (qv : Value) (hr : Related m d op b (q.depth+1) (extendSlots (Q 0) Q) p qv) :
      LocalSim m d op (Related m d op b q.depth Q) (.run p [.transport d (gap 1) true])
        (.eval ret (qv::ep) .done) :=
    localTransport (relatedStable m d op b q.depth Q stable) p qv d (gap 1) true b ep
      ((guardBoth m d op b b (q.depth+1) q.depth (extendSlots (Q 0) Q) Q (gap 1) true
        (stableExtend (stable 0) stable) stable hguard).1 d p qv (qv::ep) hr)
  change LocalSim m d op (Related m d op b q.depth Q)
    (appendPhysical (.run (wrap d f) [.opening]) [.transport d (gap 1) true])
    (.eval (rawLet opened ret) ep .done)
  exact localLet (by simp [localState,localOp]) hopen _ hafter

theorem replayChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) (F : Form) (hF : (q.child F).valid m d)
    (body : F.body=some q.goal) (hz : 0<q.depth) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (x : Cell) :
    LocalSim m d op (Related m d op q.goal q.depth Q)
      (.run x [.build (q.child F) xs,.unseal,.transport d (gap 1) true])
      (.eval (replayBranch h rec F).term e .done) := by
  let fterm := (rec (q.child F) hF).term
  let dd := canonicalDefaults h ⟨0,hz⟩
  have hfirst := sound (q.child F) hF (by simp [Plan.child]; omega) Q stable xs e hp x
  have hfit : F.fits q.depth := validFits hF
  have hb : q.goal.fits 1 := by
    cases F <;> simp [Form.body] at body
    · rw [←body]; exact hfit
    · rw [←body]; exact ((Bool.and_eq_true _ _).mp hfit).1
  have hextract : ∀ {x : Cell} {v : Value} {P : SlotBank},Related m d op F q.depth P x v→
      ∀ T,Stable T→∀ w,LocalSim m d op (Related m d op q.goal (q.depth+1) (extendSlots T P))
        (.run x [.opening]) (openCall v w) := by
    cases F <;> simp [Form.body] at body
    · rw [←body]; exact id
    · rw [←body]; exact id
  have hraw : (replayBranch h rec F).term=replayRaw F q.goal fterm dd.term := by
    unfold replayBranch
    rw [dite_eq_left hz,dite_eq_left hF]
    cases F <;> simp [Form.body] at body
    · rename_i b
      have he : q.goal=b := body.symm
      change (if ee : q.goal=b then
        castType (congrArg valueType ee.symm)
          (replayOpened b q.depth hz (by rw [←ee]; exact hb) (ee ▸ validFits h) (.closed b) hfit rfl
            (rec (q.child (.closed b)) hF) dd) else fallback h).term=_
      erw [dite_eq_left he]
      erw [castTypeTerm,replayOpenedRaw]
      simp [replayRaw,he]
      rfl
    · rename_i b
      have he : q.goal=b := body.symm
      change (if ee : q.goal=b then
        castType (congrArg valueType ee.symm)
          (replayOpened b q.depth hz (by rw [←ee]; exact hb) (ee ▸ validFits h) (.fold b) hfit rfl
            (rec (q.child (.fold b)) hF) dd) else fallback h).term=_
      erw [dite_eq_left he]
      erw [castTypeTerm,replayOpenedRaw]
      simp [replayRaw,he]
      rfl
  rw [hraw]
  change LocalSim m d op _ (appendPhysical (.run x [.build (q.child F) xs]) [.unseal,.transport d (gap 1) true]) (.eval (rawLet fterm _) e .done)
  apply localLet (by simp [localState,localOp]) hfirst
  intro f v hv
  exact replayAfterFirst q h F q.goal hb hfit hz hextract Q stable xs e hp f v hv

#print axioms replayChild
end Aperture.Graded.Port.DirectReader
