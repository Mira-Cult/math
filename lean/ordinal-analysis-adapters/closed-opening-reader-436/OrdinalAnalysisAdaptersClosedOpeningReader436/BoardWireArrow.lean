import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardWireApp
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem wireArrowCore {m d : Nat} {op : ParameterFreeReaders.Op}
    {ao bo A B C D : Form} (wa : WireShape ao) (wb : WireShape bo)
    (dir : Bool) (z r s za zb : Nat) (Q R : SlotBank)
    (hq : ∀ i,Stable (Q i)) (hr : ∀ i,Stable (R i))
    (hsource : (Form.arr A B).fits za) (htarget : (Form.arr C D).fits zb)
    (hin : inputPadRaw (.arr wa wb) dir=padRaw (.arr A B))
    (hout : outputPadRaw (.arr wa wb) dir=padRaw (.arr C D))
    (w u t : Raw.Stencil 0) (hw : Raw.decide w=.arrow u t)
    (inv : ∀ x v e,Related m d op C s R x v →
      LocalSim m d op (Related m d op A r Q) (.run x [.wire u z (!dir)])
        (wireConfigDir wa (!dir) v e))
    (fwd : ∀ x v e,Related m d op B r Q x v →
      LocalSim m d op (Related m d op D s R) (.run x [.wire t z dir])
        (wireConfigDir wb dir v e))
    (x : Cell) (v : Value) (e : List Value)
    (rel : Related m d op (.arr A B) r Q x v) :
    LocalSim m d op (Related m d op (.arr C D) s R) (.run x [.wire w z dir])
        (wireConfigDir (.arr wa wb) dir v e) := by
  let ep := v::e
  let result := Term.app (.app (padRaw (.arr A B)) (.var 1)) (.app (wireRawDir wa (!dir)) (.var 0))
  let ret := Term.app (wireRawDir wb dir) (.var 0)
  let body := rawTick (rawLet result ret)
  have entry : QuietPath op (wireConfigDir (.arr wa wb) dir v e)
    (.eval (rawTick (.app (padRaw (.arr C D)) (.lam body))) ep .done) := by
    unfold wireConfigDir wireRawDir bodyRaw
    rw [hin,hout]
    exact .step rfl (.refl _)
  apply LocalSim.quiet entry
  apply localPay (relatedStable m d op (.arr C D) s R hr)
  intro a ha
  have hstep : step (board m d) x [] a (.wire w z dir)=.run (wrap d (.arr u t z dir x)) [] := by
    simp [step,board,hw]
  rw [hstep]
  apply localPadLambda
  apply relatedWrap htarget hr
  intro y q hy
  let ep' := q::ep
  have hentry : QuietPath op (.call (.lam body ep) q .done)
    (.eval (rawTick (rawLet result ret)) ep' .done) := .step rfl (.refl _)
  apply LocalSim.quiet hentry
  apply localPay (relatedStable m d op D s R hr)
  intro b hb
  let invp : Position := .run y [.wire u z (!dir)]
  let fn := padValue (.arr A B) ep' v
  let arg := Term.app (wireRawDir wa (!dir)) (.var 0)
  have hi : LocalSim m d op (Related m d op A r Q) invp (.eval arg ep' .done) :=
    LocalSim.quiet (wireInvoke wa (!dir) (e:=ep') (i:=0) rfl) (inv y q ep' hy)
  have hc (p : Cell) (nv : Value) (hp : Related m d op A r Q p nv) :
      LocalSim m d op (Related m d op B r Q) (.run p [.call (wrap d x)]) (.call fn nv .done) :=
    (relatedWrap hsource hq rel ep') p nv hp
  have hcall : LocalSim m d op (Related m d op B r Q)
      (appendPhysical invp [.call (wrap d x)])
      (.eval result ep' .done) :=
    LocalSim.quiet (padFunctionStart op (.arr A B) arg ep' 1 v rfl)
      (localThenCall fn (by simp [invp,localState,localOp]) hi _ hc)
  have hout' (p : Cell) (nv : Value) (hp : Related m d op B r Q p nv) :
      LocalSim m d op (Related m d op D s R) (.run p [.wire t z dir]) (.eval ret (nv::ep') .done) :=
    LocalSim.quiet (wireInvoke wb dir (e:=nv::ep') (i:=0) rfl) (fwd p nv (nv::ep') hp)
  change LocalSim m d op (Related m d op D s R)
    (appendPhysical (appendPhysical invp [.call (wrap d x)]) [.wire t z dir])
    (.eval (rawLet result ret) ep' .done)
  exact localLet (by simp [invp,appendPhysical,localState,localOp]) hcall _ hout'

#print axioms wireArrowCore
end Aperture.Graded.Port.DirectReader
