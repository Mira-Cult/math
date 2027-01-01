import ArithmeticCalculusL2.TypedProof

set_option autoImplicit false
namespace ArithmeticCalculusL2
open Z3Source

/-- Eliminate an unused set parameter from an actual arithmetic-gated
Stock derivation by the empty-set comprehension theorem, not by an
unproved deletion rule. The target formula itself is unchanged. -/
noncomputable def closeSet {a : Fm}
    (ha : a.wf [0,0] = true)
    (p : Checked [0,1] [] [a.lift .real 0]) : Checked [0,0] [] [a] := by
  let c := Checked.comprehension [0,0] .bot (by decide) (by decide) (by decide)
  let q := Checked.wkL (specFormula .nat .bot) (by decide) p
  have h : (Z3Source.Seq.mk [] [a]).wf [0,0] = true := by simp [Z3Source.Seq.wf,ha]
  let r := Checked.exL (c:=[0,0]) (G:=[]) (D:=[a]) .real (specFormula .nat .bot) (by decide) (by decide) h q
  exact Checked.applyCut c r

#print axioms closeSet
end ArithmeticCalculusL2
