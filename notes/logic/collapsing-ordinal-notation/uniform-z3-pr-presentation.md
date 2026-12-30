# A primitive-recursive presentation of the grade-zero order

The [uniform well-foundedness theorem](uniform-z3-b0.md) uses the exact deployed finite term checker and comparator,
arithmetized by their computation graphs. It is not necessary to emit a
primitive-recursive decision algorithm on the bare original constructor
code in order to have an ordinary primitive-recursive *presentation of
that same order*. Here is an exact alternative, with its changed code
presentation made explicit.

Fix a deterministic numerical register machine M implementing the total
boolean validity V0 and exact three-way comparison C0 from the actual
finite syntax. Regard ill-decoded inputs as invalid; their comparison can
be totalized in any fixed way (it is only used between valid inputs).
For n, let H(n) be the canonical first-halting transcript of a deterministic
machine which computes V0(i) for every i≤n and C0(i,j) for every i,j≤n
and outputs the whole finite array. The computations are arithmetically
total, by the finite syntax and explicit-fuel recursions of the main
note, and an ordinary numerical induction constructs the finite whole
array computation. Thus PA proves for every n existence and uniqueness
of this canonical finite transcript. It is not claimed that H is a
primitive-recursive function of n. Fix a primitive-recursive canonical
coding of finite register-machine configurations and finite lists;
checking every recorded transition, the unique initial state, terminal
halt, and no earlier halt is primitive recursive on the full finite
transcript code. Include the canonical finite output array in the transcript.

Let Q be the numerical pairs (n,h) such that h passes this checker at n
and its validity entry for n is true. Q has a primitive-recursive
membership predicate. For two Q-pairs (n,h) and (m,k), select h if n≥m,
otherwise k, and read the comparison-array entry (n,m), returning its
strict-lt flag. This is primitive recursive on the pair codes, and the
machine correctness/uniqueness proof establishes in PA that this entry
equals the actual C0(n,m). Since each original legal term-code n has
exactly one Q-pair, the projection (n,h)↦n is an order isomorphism onto
the original legal domain, proven in Z3 (and all arithmetic
well-definedness assertions in PA). Given a descending function on Q,
comprehend its pointwise first projections to obtain a genuine descent
in B0; conversely for any sequence in B0, comprehension of the unique
canonical transcript relation supplies its lift. Thus the exact
well-foundedness result of the main note holds for this PR presentation.

To use a relation on all N, put Q first in its strict comparator order
and the complement in ascending natural order. Its domain and relation
are primitive recursive, and any infinite descent eventually remains
in one of the two parts, contradiction by the main theorem or induction
on natural numbers. This recoding is exact on B0's order, while the
invalid-code padding has its explicit ordinary order interpretation.

This avoids proving an additional primitive-recursive resource bound
for the *uncertified original code* and is not an emitted Stock
Formula.formula PRCode result: the register machine and its finite
transcript checker must still be compiled into the literal PR
constructors if such code is required. In particular it is not a
substitution of the separate raw source-marker PR checker for the full
arbitrary-support surface comparator.
