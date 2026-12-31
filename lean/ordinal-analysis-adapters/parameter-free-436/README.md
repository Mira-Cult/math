# Parameter-free reader capabilities

The checked [parameter-free reader language](../../parameter-free-readers/README.md)
and [literal numerical history coding](../../parameter-free-readers/coding-adapter/README.md)
instantiate the neutral history-order, typed-PR legality and comparison, and
rooted accessibility capabilities in [ReaderCapabilities.lean](ReaderCapabilities.lean).
They use actual legal histories and every transition of the explicit reader,
including private steps and all draws. The dispatcher is supplied as a literal
ternary PR program.

The `parameter-free host` scope identifies the reader representation of Article 6,
not an independently checked object-`Π¹₁-CA₀` well-foundedness derivation,
finite-ID proof extraction, or exact ordinal supremum. These obligations
remain distinct. Use Lean 4.36.0 with `lake build`.
