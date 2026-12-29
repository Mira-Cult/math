import SourceProofTransport.Source.StockIndCheckedShell
import SourceProofTransport.Source.StockShapeWell

/-! Propagate ordered bracket typing through checked Ind proof contexts.
This is independent of thermal proof fuel and material fillings. -/
namespace StockIndShellTyping
open Z3Source RichGentzen RichGentzen.Signed
open StockIndCheckedShell StockShapeWell

theorem betaIn {k s : Nat} {a w : E}
    (p : OK k [] (.ap (.abs s a) w) .fm) : OK k [] (E.plug w 0 a) .fm := by
  cases p with
  | ap u v =>
    cases u with
    | abs fit body => exact plugGround body v

theorem shell {k : Nat} {C D : Br} {f : Tree → Tree} (h : Shell k C D f)
    (W : typed k C) : typed k D := by
  induction h with
  | here C => exact W
  | notT a mark h ih =>
    have x : OK k [] (.neg a) .fm := W _ mark
    cases x with | neg A => exact ih (consNeg W A)
  | notF a mark h ih =>
    have x : OK k [] (.neg a) .fm := W _ mark
    cases x with | neg A => exact ih (consPos W A)
  | andT a b mark h ih =>
    have x : OK k [] (.conj a b) .fm := W _ mark
    cases x with | conj A B => exact ih (consPos (consPos W B) A)
  | andFL a b p mark _ h ih =>
    have x : OK k [] (.conj a b) .fm := W _ mark
    cases x with | conj A _ => exact ih (consNeg W A)
  | andFR a b p mark _ h ih =>
    have x : OK k [] (.conj a b) .fm := W _ mark
    cases x with | conj _ B => exact ih (consNeg W B)
  | allT s a x mark ty h ih =>
    have t : OK k [] (.all s a) .fm := W _ mark
    cases t with | all _ u => exact ih (consPos W (plugGround u ty))
  | fresh s a n mark _ h ih =>
    have t : OK k [] (.all s a) .fm := W _ mark
    cases t with | all f u => exact ih (consNeg W (plugGround u (.p f)))
  | betaT s a x mark h ih => exact ih (consPos W (betaIn (W _ mark)))
  | betaF s a x mark h ih => exact ih (consNeg W (betaIn (W _ mark)))

end StockIndShellTyping
