# Fixed-stage aggregate traversal in finite-order arithmetic

This optional source adapter leaves pure operator formation and ordinary order semantics in [aggregate-436](../aggregate-436/). It gives a literal accepted Stock proof for the all-step numerical receipt order of the auxiliary traversal of each exact synthesized stage.

* `stageTraversalComp`: actual computation candidate in every Henkin model of the indicated grade.
* `stageTraversalStock`: for every successful fixed ordinary stage synthesis at grade (g), there exists an accepted object-(Z_{g+2}) proof of the literal traversal receipt well-order sentence.

This proves normalization of the traversal, not yet the source-language well-foundedness of the structural address order of the pure stage (Article 4, Theorem 13.1(i)). The structural order remains defined independently of the traversal. The generic constructor closure and traversal transport modules do not assume the desired order well-foundedness, but the specific numerical address/receipt bridge is a distinct remaining theorem.

The exact host traversal bridge also provides:
* `TraversalEval`: `SRun.traversalEval` and `pureEvalTraversal` realize the independent pure evaluator by silent selected source steps.
* `TraversalTags`: actual Church selection and binary/indexed child traces.
* `TraversalObservations`: `ConstructorOf.observed` and `ChildOf.observed` yield the exact tag/child reply traces for the six pure ground constructors; `ReplyRun.native` lifts each erased trace to the actual selected syntax.

These observations are host exactness results. The specific arbitrary-model local constructor and comparison bridge remains separate.

Lean 4.36.0; import `StageTraversalStock` or `TraversalObservations`.


## Literal fixed-stage numerical position theorem

Import `TraversalPositionStock`. The actual independent stage synthesis
`ordinarySemanticStage g b = some t` implies that the Stock checker accepts
an object-(Z_{g+2}) proof of the well-order sentence for
`paddedPositionBefore (tmCode (OrderTraversal.traversal t))`
(`NativeLongAsk.OrderSemantic.TraversalPosition.fixedStageStock`).

The numerical order is explicit: canonical tag and selected-child path receipts,
flat lists of backward-referencing constructor rows, least receipt per address,
and the actual pure address comparator. Invalid positions form an initial
numerically ordered block. The proof is in every relevant Henkin model, using
source dependency induction, internal numerical induction, and the local sum,
product, indexed-sum and exponent closure arguments; the product comparison
orders the second factor first, exactly as the pure structural comparator.

`TraversalPathExactness` checks source-acceptance correspondence to actual
selected steps, full finite receipt paths, selected-label projections, and
the final query condition in the standard host semantics. The full flat
position receipt equivalence to the independently defined pure address carrier,
and the corresponding exact structural-order isomorphism, are separate from
this literal numerical well-order proof. No such isomorphism is claimed here.
