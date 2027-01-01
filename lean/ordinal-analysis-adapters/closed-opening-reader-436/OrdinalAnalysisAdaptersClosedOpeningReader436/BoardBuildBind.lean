import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderDirected
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def BuilderSound {m d : Nat} (op : ParameterFreeReaders.Op) (rec : Builder m d) (n : Nat) : Prop :=
  ∀ (q : Plan) (h : q.valid m d),q.fuel<n→∀ (Q : SlotBank), (∀ i,Stable (Q i))→
    ∀ (xs : List Cell) (e : List Value),EnvPool m d op q Q xs e→
    ∀ x,LocalSim m d op (Related m d op q.goal q.depth Q) (.run x [.build q xs])
      (.eval (rec q h).term e .done)

theorem bindArrowRaw {Γ : List Ty} (A B : Form) (z : Nat) (ha : A.fits z) (hb : B.fits z)
    (body : Checked (valueType A::Γ) (valueType B)) :
    (bindArrow A B z ha hb body).term=.app (padRaw (.arr A B)) (.lam (rawTick body.term)) := by
  simp [bindArrow,Checked.app,Checked.appendEnv,Checked.lam,Checked.tick,Checked.letIn,Checked.weaken,Checked.draw,padRawExact,rawTick]

theorem bindClosedRaw {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B)) :
    (bindClosed B z hb body).term=.app (padRaw (.closed B)) (.gen (.lam (rawTick body.term))) := by
  simp [bindClosed,Checked.app,Checked.appendEnv,Checked.lam,Checked.gen,Checked.tick,Checked.letIn,Checked.weaken,Checked.draw,rawTick]
  erw [padRawExact]

theorem bindFoldRaw {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1) (hp : B.plain)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B)) :
    (bindFold B z hb hp body).term=.app (padRaw (.fold B)) (.gen (.lam (rawTick body.term))) := by
  simp [bindFold,Checked.app,Checked.appendEnv,Checked.lam,Checked.gen,Checked.tick,Checked.letIn,Checked.weaken,Checked.draw,padRawExact,rawTick]

theorem envLambda {m d op Q q xs e} {a b : Form} {x : Cell} {v : Value}
    (hp : EnvPool m d op q Q xs e) (h : Related m d op a q.depth Q x v) :
    EnvPool m d op (q.lambda a b) Q (x::xs) (v::e) := by
  obtain ⟨vs,defs,rfl,hp,hd⟩:=hp
  exact ⟨v::vs,defs,rfl,.val h hp,hd⟩

theorem relatedClosureArrow {m d : Nat} {op : ParameterFreeReaders.Op} (q : Plan) (A B : Form)
    (Q : SlotBank) (hq : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (t : Term)
    (child : ∀ ys ev,EnvPool m d op (q.lambda A B) Q ys ev→∀ y,
      LocalSim m d op (Related m d op B q.depth Q) (.run y [.build (q.lambda A B) ys]) (.eval t ev .done)) :
    Related m d op (.arr A B) q.depth Q (.clos (q.lambda A B) xs) (.lam (rawTick t) e) := by
  intro x v hx
  apply LocalSim.quiet (.step rfl (.refl _) : QuietPath op (.call (.lam (rawTick t) e) v .done)
    (.eval (rawTick t) (v::e) .done))
  apply localPay (relatedStable m d op B q.depth Q hq)
  intro digit hd
  exact child (x::xs) (v::e) (envLambda hp hx) x

theorem closureOpenStart (op : ParameterFreeReaders.Op) (t : Term) (e : List Value) (w : Value) :
    QuietPath op (openCall (.poly (.lam (rawTick t)) e) w)
      (.eval (rawTick t) (w::e) .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem relatedClosureOpen {m d : Nat} {op : ParameterFreeReaders.Op}
    (q : Plan) (B : Form) (Q : SlotBank) (hq : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (t : Term)
    (child : ∀ T,Stable T→∀ w,
      LocalSim m d op (Related m d op B q.depth (extendSlots T Q))
        (.run (.clos q xs) [.build q (xs.map (.guard d (.shift 1) false))]) (.eval t (w::e) .done))
    (r : Nat) (he : q.depth=r+1) :
    ∀ T,Stable T→∀ w,
      LocalSim m d op (Related m d op B (r+1) (extendSlots T Q)) (.run (.clos q xs) [.opening])
        (openCall (.poly (.lam (rawTick t)) e) w) := by
  intro T hT w
  apply LocalSim.quiet (closureOpenStart op t e w)
  apply localPay (relatedStable m d op B (r+1) (extendSlots T Q) (stableExtend hT hq))
  intro digit hd
  -- q is the actual child plan, whose depth already accounts for opening.
  change LocalSim m d op _ (.run (.clos q xs) [.build q (xs.map (.guard d (.shift 1) false))]) _
  simpa [he] using child T hT w

theorem invokeLocal {m d : Nat} {op : ParameterFreeReaders.Op} {R : Cell→Value→Prop}
    {p : Position} {Γ Δ A e} (t : Checked Δ A) (pf : ∀ a∈Δ,a.parameterFree)
    (xs : Args Γ Δ) (vs : List Value) (ha : ArgsQuiet op e xs vs) (stable : Stable R)
    (h : LocalSim m d op R p (.eval t.term vs .done)) :
    LocalSim m d op R p (.eval (invoke t pf xs).term e .done) := by
  obtain ⟨c,hc,hm⟩:=invokeMatch t pf xs vs ha
  exact LocalSim.quiet hc (h.transport hm stable)

/-- Actual bound arrow closure: the child computation consumes its
own Build draw on every invocation, including all captures. -/
theorem bindArrowChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) {a b : Form} (he : q.goal=.arr a b)
    (hc : (q.lambda a b).valid m d) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) :
    LocalSim m d op (Related m d op q.goal q.depth Q) (.run (wrap d (.clos (q.lambda a b) xs)) [])
      (.eval (bindBranch h rec).term e .done) := by
  have hg : (Form.arr a b).fits q.depth := he ▸ validFits h
  let body := rec (q.lambda a b) hc
  have hraw : (bindBranch h rec).term=.app (padRaw (.arr a b)) (.lam (rawTick body.term)) := by
    unfold bindBranch
    split
    · rename_i a' b' eq
      have hh : a'=a ∧ b'=b := Form.arr.inj (eq.symm.trans he)
      obtain ⟨rfl,rfl⟩:=hh
      rw [dite_eq_left hc]
      erw [castTypeTerm,bindArrowRaw]
    · simp_all
    · simp_all
    · rename_i no _ _
      exact False.elim (no a b he)
  rw [hraw,he]
  apply localPadLambda
  apply relatedWrap hg stable
  apply relatedClosureArrow q a b Q stable xs e hp
  intro ys ev hpool y
  exact sound _ hc (by simp [Plan.lambda,Plan.child]; omega) Q stable ys ev hpool y

#print axioms bindArrowChild
end Aperture.Graded.Port.DirectReader
