import GuardedSequent.Certificate.Printer
import GuardedSequent.Certificate.Example
/-! A fully executable, reusable printer for the empty-predicate witness
example. Build a finite tree, check it against the original stock proof, and
reject substitutions of malformed evidence. -/
namespace RichGentzen.Example
open Z3Source

def closeEmpty : E → Tree
  | .neg (.conj a b) =>
    match a with
    | .ap (.abs s x) u => .notF (.conj a b) (.andT a b (.betaT s x u .bot))
    | _ => .bot
  | _ => .bot

def vacuous : E → Tree
  | .neg (.conj g (.neg (.conj p q))) =>
    .notF (.conj g (.neg (.conj p q)))
    (.andT g (.neg (.conj p q)) (.notT (.conj p q) (.andF p q (closeEmpty p) (closeEmpty q))))
  | _ => .bot

def expose (n : Nat) (f : E → Tree) : E → Tree
  | .all s a => .fresh s a n (f (E.plug (.p s n) 0 a))
  | _ => .bot

def chooseEmpty (a : E) : Tree :=
  let side := E.plug empty 0 a
  let witness := expose 0 (expose 1 vacuous) side
  .notF (.all 1 (.neg (.conj a a)))
    (.allT 1 (.neg (.conj a a)) empty
      (.notT (.conj side side) (.andF side side witness witness)))

def printEmpty : Tree := chooseEmpty (good eqZero)

theorem agreement : translate Ctx.z2 ⟨[],[stockSentence]⟩ = [Signed.neg (sentence eqZero)] := by
  rfl

theorem verified : pairCheck Ctx.z2 stockTree printEmpty = true := by decide

theorem rejectFake : pairCheck Ctx.z2 stockTree Tree.bot = false := by decide

def reuseFirstFresh : Tree :=
  let a := good eqZero
  let side := E.plug empty 0 a
  let witness := expose 0 (expose 0 vacuous) side
  .notF (.all 1 (.neg (.conj a a)))
    (.allT 1 (.neg (.conj a a)) empty
      (.notT (.conj side side) (.andF side side witness witness)))

theorem rejectCapture : pairCheck Ctx.z2 stockTree reuseFirstFresh = false := by decide

#print axioms agreement
#print axioms verified
#print axioms rejectCapture
end RichGentzen.Example
