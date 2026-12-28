import ArithmeticCalculus.Support

#check @Z3Source.Support.finiteSupport
#check @Z3Source.infer_embedNext
example : Z3Source.Support.inferOmega (.eqRefl .nat (.num .zero)) =
    some ⟨[], [Z3Source.Fm.eqN .zero .zero]⟩ := by decide
