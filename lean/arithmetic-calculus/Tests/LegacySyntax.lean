import ArithmeticCalculus.Embedding

open Z3Source
#check @infer
#check @infer_embedNext
#check @Pf.rec
example : infer Ctx.z2 (.comp .nat (.eqN (.var 0) .zero)) =
    some ⟨[], [compFormula .nat (.eqN (.var 0) .zero)]⟩ := by decide
