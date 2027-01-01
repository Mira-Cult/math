import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireArrow
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def pairWireResult (U : Form) : Term :=
  .app (.spec (.app (padRaw U) (.var 1))) (.var 0)

def pairWirePoly {b : Form} (U : Form) (wb : WireShape b) (dir : Bool) : Term :=
  .lam (rawTick (rawLet (pairWireResult U) (.app (wireRawDir wb dir) (.var 0))))

theorem pairResultStart (op : ParameterFreeReaders.Op) (U : Form) (v w : Value) (e : List Value) :
    QuietPath op (.eval (pairWireResult U) (w::v::e) .done)
      (.ret (padValue U (w::v::e) v) (.opening (.arg (.var 0) (w::v::e) .done))) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact (padInvoke (op:=op) U (e:=w::v::e) (i:=1) rfl).append
    (.opening (.arg (.var 0) (w::v::e) .done))

theorem wirePairCore {m d : Nat} {op : ParameterFreeReaders.Op}
    {b U : Form} (wb : WireShape b) (root : WireShape U)
    (dir : Bool) (z r s za zb : Nat) (Q R : SlotBank)
    (hq : ∀ i,Stable (Q i)) (hr : ∀ i,Stable (R i))
    (hsource : U.fits za) (htarget : U.fits zb)
    (hbody : ∀ (j : Nat) (P : SlotBank) (x : Cell) (v : Value),
      Related m d op U j P x v ↔
      ∀ (T : Cell→Value→Prop),Stable T→∀ w,
        LocalSim m d op (Related m d op b (j+1) (extendSlots T P)) (.run x [.opening]) (openCall v w))
    (hraw : wireRawDir root dir=
      .lam (rawTick (.app (padRaw U) (.gen (pairWirePoly U wb dir)))))
    (w u : Raw.Stencil 0) (hw : Raw.decide w=.paired u)
    (fwd : ∀ (T : Cell→Value→Prop),Stable T→∀ x v e,
      Related m d op b (r+1) (extendSlots T Q) x v →
      LocalSim m d op (Related m d op b (s+1) (extendSlots T R)) (.run x [.wire u (z+1) dir])
        (wireConfigDir wb dir v e))
    (x : Cell) (v : Value) (e : List Value)
    (rel : Related m d op U r Q x v) :
    LocalSim m d op (Related m d op U s R) (.run x [.wire w z dir])
        (wireConfigDir root dir v e) := by
  let ep := v::e
  let result := pairWireResult U
  let ret := Term.app (wireRawDir wb dir) (.var 0)
  let body := rawTick (rawLet result ret)
  have entry : QuietPath op (wireConfigDir root dir v e)
    (.eval (rawTick (.app (padRaw U) (.gen (.lam body)))) ep .done) := by
    unfold wireConfigDir
    rw [hraw]
    exact .step rfl (.refl _)
  apply LocalSim.quiet entry
  apply localPay (relatedStable m d op U s R hr)
  intro a ha
  have hstep : step (board m d) x [] a (.wire w z dir)=.run (wrap d (.pair u z dir x)) [] := by
    simp [step,board,hw]
  rw [hstep]
  apply localPadPoly
  apply relatedWrap htarget hr
  apply (hbody s R _ _).mpr
  intro T hT q
  let ep' := q::ep
  have hentry : QuietPath op (openCall (.poly (.lam body) ep) q)
    (.eval (rawTick (rawLet result ret)) ep' .done) := by
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    apply QuietPath.step rfl
    exact .refl _
  apply LocalSim.quiet hentry
  apply localPay (relatedStable m d op b (s+1) (extendSlots T R) (stableExtend hT hr))
  intro j hj
  have hwrap := relatedWrap hsource hq rel ep'
  have hold := (hbody r Q _ _).mp hwrap T hT q
  have ho : LocalSim m d op (Related m d op b (r+1) (extendSlots T Q))
      (.run (wrap d x) [.opening]) (.eval result ep' .done) :=
    LocalSim.quiet (pairResultStart op U v q e)
      (hold.transport (openCallExtended _ q ep)
        (relatedStable m d op b (r+1) (extendSlots T Q) (stableExtend hT hq)))
  have hret (p : Cell) (nv : Value) (hp : Related m d op b (r+1) (extendSlots T Q) p nv) :
      LocalSim m d op (Related m d op b (s+1) (extendSlots T R)) (.run p [.wire u (z+1) dir])
        (.eval ret (nv::ep') .done) :=
    LocalSim.quiet (wireInvoke wb dir (e:=nv::ep') (i:=0) rfl) (fwd T hT p nv (nv::ep') hp)
  change LocalSim m d op (Related m d op b (s+1) (extendSlots T R))
    (appendPhysical (.run (wrap d x) [.opening]) [.wire u (z+1) dir])
    (.eval (rawLet result ret) ep' .done)
  exact localLet (by simp [localState,localOp]) ho _ hret

#print axioms wirePairCore
end Aperture.Graded.Port.DirectReader
