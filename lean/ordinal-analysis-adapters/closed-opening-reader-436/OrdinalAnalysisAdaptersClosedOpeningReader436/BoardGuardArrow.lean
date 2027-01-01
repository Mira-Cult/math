import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLocalLet
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

/-- Structural higher-order guard step. The two recursive hypotheses
are exactly the inverse argument guard and forward result guard.
They act on smaller formulas, and the numerical guard depth itself
only pays the physical call/transport steps. -/
theorem guardArrowCore {m d : Nat} {op : ParameterFreeReaders.Op}
    {a b A B C D : Form} {r s : Nat} {Q R : SlotBank} {l : Link} {dir : Bool}
    (stable : ∀ i,Stable (R i))
    (argPad : ∀ h y w e,Related m d op C s R y w →
      Related m d op A r Q (.guard h l (!dir) y) (padValue a e w))
    (retPad : ∀ h y w e,Related m d op B r Q y w →
      Related m d op D s R (.guard h l dir y) (padValue b e w))
    (h : Nat) (x : Cell) (v : Value) (e : List Value)
    (hr : Related m d op (.arr A B) r Q x v) :
    Related m d op (.arr C D) s R (.guard h l dir x) (padValue (.arr a b) e v) := by
  intro y w hy
  let ep := w::v::e
  let result := Term.app (.var 1) (.app (padRaw a) (.var 0))
  let ret := rawTick (.app (padRaw b) (.var 0))
  have hc : QuietPath op (.call (padValue (.arr a b) e v) w .done)
      (.eval (rawTick (rawLet result ret)) ep .done) := .step rfl (.refl _)
  apply LocalSim.quiet hc
  apply localPay (relatedStable m d op D s R stable)
  intro digit hd
  cases h with
  | zero => exact localBlocked
  | succ h =>
    let xx : Cell := .guard h l (!dir) y
    let vv := padValue a ep w
    have hh := hr xx vv (argPad h y w ep hy)
    have oldCall : LocalSim m d op (Related m d op B r Q)
        (.run xx [.call x]) (.eval result ep .done) := by
      intro hp ht
      obtain ⟨ht',eq⟩:=arrowGuardArgument op a w v e ht
      change readerTree op (.eval result ep .done) ht=_ at eq
      rw [eq]
      exact hh hp ht'
    have afterCall : ∀ z u, Related m d op B r Q z u →
       LocalSim m d op (Related m d op D s R) (.run z [.transport h l dir]) (.eval ret (u::ep) .done) := by
      intro z u hz
      exact localTransport (relatedStable m d op D s R stable) z u h l dir b ep
        (retPad h z u (u::ep) hz)
    change LocalSim m d op (Related m d op D s R)
      (appendPhysical (.run xx [.call x]) [.transport h l dir])
      (.eval (rawLet result ret) ep .done)
    exact localLet (by simp [localState,localOp]) oldCall _ afterCall

#print axioms guardArrowCore
end Aperture.Graded.Port.DirectReader
