# Native-P pure compiler at copy cap 2

This is a macro refinement, not an assertion that a native [3] numeric successor can be produced by exact native [0],[1],[2] moves. Pinned old typed syntax / resource compiler / readback: the original research archive 09fea76d251c74b3c2573e74f19e327cf61cd3cf, graph-games-handoff/references/z2-native-p-bridge-{geometry,compiler,readback}-20261211.md. Use independent exact cap-2 bootstrap and finite pivot witness in z2-bm4-capped-bootstrap-and-exposure, and internal proof-device Tick in z2-native-p-tick-readback.

## Refinement lemma

Scale every assigned logical grade G to physical grade 2G. Ordinary interface/marker rows are unchanged. Erase the extended ★ rule entirely; it may have arbitrary actual allocation cardinality, and cannot be included in this theorem. Each remaining logical batch is size one or two, ordered, and has grade g≥1; its successor and newly installed methods have logical grades ≤g−1. Existing caller/callee marks are immutable and Call recovers whatever scaled mark chain its saved template prescribes.

A singleton uses native Batch1, at most [2] with finite [1]/[0] routing and [0] trims. Its physical bound 2g−1 is ≥2(g−1); restrict all new chains to the assigned sizes. The same argument handles an empty batch by Batch0/[1] if present. A logical pair [v₁ := R₁, v₂ := R₂]; C becomes:
  
    Batch [v₁ := R₁]; Pending(R₂, C; old variables, v₁)   (grade 2g−1)
    Batch [v₂ := R₂]; C                                  (grade ≤2g−2)

First record may save its exact assigned grade ≤2g−2 immediately, using only prefix of the available list. The intermediate active retains all 2g−1 remaining marks. It captures old ordinary references needed by R₂ or C, now including v₁ where appropriate; Part I §3 gives these exact reference rights since all ordinary records have row <H. In the second singleton the same rule propagates these rights and supplies 2g−2 remaining marks at the new record and final active. Mark positions may also serve as record positions, as Part I explicitly allows; inherited positions never move or retire between these two operations. There is no dispatch of R₁ before the second singleton, so no intervening choice/observation. Static syntactic template (R₂,C) plus stable old references is sufficient; no separate record for the pending command. Marker self-identity is defined only when it is allocated, never a strict backward reference.

This proves the same proper-configuration invariant on the **newly generated board**. It does not attempt to obtain the board of the old nonsplit [3], to equate slot numbering, or to preserve original virtual timing. In the diagonal proof, only new legal native paid paths need be embedded by prefix waiting; saved allocations are not runtime instructions of the greedy machine.

## Complete roster

- Ordinary Eval application: R₁ = T[N,ρ] uses only old free-variable references; R₂ = Arg(u,k) uses earlier u and old k. Successor evaluates M with c.
- Spec method: R₁ = Marker(D₀) depends only on older names/descriptor; R₂ = ConvK(B,+,m,ρ,k) holds the material earlier marker m and old k. Successor sends nominal m and c′ to old v. Their address inequality persists; any opaque name in ConvK is already introduced.
- WrapArrow method: R₁ = ConvT(A,−σ,m,ρ,u) uses old incoming u and old material key; R₂ = ConvK(L,σ,m,ρ,k′) uses old key and receiver, independent even of R₁. Tail call takes both newly accessible actuals.
- All other pure constructors in §§3–4 use zero or one new record per operation: E(nil/λ/pair/Λ/projection/type-application entry), ConvT, packing/arrow-router allocation, WrapPair/WrapPoly methods, Boot, and Tick. Open/Call are existing [1]/[0] macros; atomic identity uses Call. No native [3] remains.

## Readback and counted progress

Keep the source logical Batch's ordinary formal-table readback during the Pending phase. It can be computed by conceptually adjoining the second record at a fresh placeholder with the declared fields. At the actual second allocation, the placeholder receives its fresh address; simultaneous rename leaves readback invariant. In Spec the new marker is already a concrete earlier identity; there is no future-name dependency in the first constructor. Original pure Batch readback is a stutter; hence inserting Pending does not create a source step. None of these allocation macros performs a TickV ordinary Call. The incoming genuine TickV Call still consumes a distinct positive native block of [1]/[0]; its outgoing thunk force remains the next ordinary command. The private counted readback proof is unchanged.

Boot now requires 2(1+g(M)) marks, produced by explicit cap-2 [2]-and-trim bootstrap. The launch seed bound H+2(1+g(M))+2 remains O(log(n+1))+constant on the short Church numeral encoding, with fixed type-expression roster and fixed representer. Thus the same diagonal argument against exact cap-2 greedy stage totality uses capped prefix waiting at C=2 instead of C=3; the permitted comparison policy remains real constant-[2] at runtime. This proof gives no cap1 lower bound over alternative engines; the native seed fixed-[1] policy separately empties in h+2 moves. No kernel execution or physical chart/arm count claimed.