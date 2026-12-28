import OrdinalAnalysis.Spec

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v

/-- A source-indexed partial data compiler, with exact admission and
output correctness for the same source. Static proof compilation does
not require a runtime or ordinal-ranking interpretation. -/
structure CheckedCompiler (Input : Type u) (Output : Input → Type v)
    (admitted : Input → Prop) (validOutput : (i : Input) → Output i → Prop) where
  compile : (i : Input) → Option (Output i)
  exact : ∀ i, (compile i).isSome = true ↔ admitted i
  sound : ∀ i (o : Output i), compile i = some o → validOutput i o

end OrdinalAnalysis
