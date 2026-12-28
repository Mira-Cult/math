import GuardedSequent
open RichGentzen
#check E
#check Signed
#check NumEq
#check Proves
#check @Tree.audited
#check @Direct.correct
#check @Stock.checked
#check @Stock.correct
#check @Stock.succeeds
example (c : Z3Source.Ctx) (p : Z3Source.Pf) :
    (Stock.run c p).isSome =
        (decide (1 < c.length) && (Z3Source.infer c p).isSome) :=
  Stock.succeeds

/-- A closed, actual Stock identity; acceptance yields a concrete Tree. -/
example : (Stock.run Z3Source.Ctx.z2 (.id .bot)).isSome = true := by
  rw [Stock.succeeds]
  decide

/-- Rejected open-index input at the empty context ceiling. -/
example : (Stock.run [] (.id .bot)).isSome = false := by
  rw [Stock.succeeds]
  decide
