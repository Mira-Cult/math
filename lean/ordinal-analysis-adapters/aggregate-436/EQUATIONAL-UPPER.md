# Direct equational proof of the pure aggregate upper bound

**Scope.** This replaces the auxiliary reader-normalization argument for
the pure aggregate upper (Article 4, autonomous operators). It does not
replace the independently checked physical lower embedding, nor identify
the resulting hierarchy with a previously known first-order scalar
collapsing alphabet. The ground order is defined using finite terms,
equations and finite position certificates; its ordering and proof of
well-foundedness do not use operational traces, a proof predicate, or
ordinal ranks.

## Theorem (fixed-stage equational order)

For each external finite grade g and external finite budget b, the
published open pure aggregate stage has an alternative effective
presentation as an equational finite-position order. At every finite
input order k its admitted bare addresses, with their original
comparison, are exactly those of the published open stage. For an
arbitrary coded well-order X, its finite-support extension is a
well-order, provably in Z_(g+2). The same holds for each externally fixed
finite initial aggregate and for its ordinary least Bachmann–Howard
collapse. The old effective lower embeddings into the corresponding
aggregate/collapse transfer to the same finite alphabet; together with
the strict fixed-cut upper they give the same exact cofinal supremum
alpha_(g+2), and externally over g the same alpha_omega. There is no
claim that Z_(g+2) proves well-foundedness of the single grade-g master
union.

## 1. Equational syntax and positions

Erase all term-level type annotations, type abstractions and type
applications in the **pure** formation language. Keep ordinary lambda
abstraction and application, as well as inert distinct tags. Let
e ~ e' be finite beta-conversion (with congruence), on the resulting raw
term language. This is an equivalence of syntax, not a reduction
schedule. Inert tags implement 0, 1, input order parameters X_i, binary
sum and product, omega exponentiation and numerical indexed sum.
Each curried primitive is an ordinary finite lambda expression ending
in its corresponding inert constructor. Church numerals nu(n) are
finite raw expressions. In particular, an indexed constructor S(f)
means the ordered sum with n-th operand f nu(n), not an instruction to
execute a query.

A position certificate is a finite tree. Its root gives an equation
between the given expression and the relevant inert head; the remaining
data give the position constructor and its subcertificates:

* 1 has one position; 0 has none; X_i has the positions of X_i.
* A+B has the tagged left and right positions.
* A B has pairs, with B coordinate primary.
* omega^A has finite nonincreasing words of A-positions, including the
  empty word, ordered lexicographically with proper prefix smaller.
* S(f) has positions (n,p), with p licensed at f nu(n); compare n
  first and p second.

The base comparisons and these syntactic rules define the comparator.
To license a position require existence of a finite certificate; this
does not assume any premise of termination or well-foundedness.
Substitution and congruence are the ordinary capture-free de Bruijn
operations.

The following syntactic facts all have first-order arithmetic proofs
uniform over internal finite codes. Parallel beta reduction has the
substitution lemma by finite derivation induction. Simultaneous
development contracts all visible redexes; the triangle lemma follows
by induction on a parallel derivation. Thus two parallel steps have a
common development. Iterating the diamond by a finite rectangular
grid gives confluence of the reflexive-transitive closure, and
symmetry/transitivity give a common reduct for each finite conversion
certificate. Inert head tags are never rewritten; their arities and
distinctness therefore give cancellation of matching head constructors
and impossibility of distinct head constructors being convertible.
This proves the exact position introduction/readback formulas above,
including preservation in both directions under an equation e ~ e'.
For a finite word collect the numerical witnesses for its finitely many
child positions by least-number search and full numerical induction;
no set choice or external standardness of the length is required.
These arguments apply in nonstandard models just as finite derivation
induction does. No claim of normalization of the untyped equation
language is made or needed.

## 2. Logical relation, with explicit sorts

Write E_0=N and let E_(j+1) be the next set sort over E_j. At proper kind
a candidate is a subset of raw expression codes, closed under ~. It is
therefore data of sort E_1. For candidates A,B use
  A => B = {f : forall a in A, f a in B}.
For a family F indexed by admitted data of kind K, use
  forall_K F = {t : forall H of kind K, t in F(H)}.
Both are again saturated.

At a function kind, an admissible semantic datum is a total extensional
family between semantic data of the operand and output kinds. Use the
finite-kind indexed-family representation already used for the typed
formation interpretation: a family returning proper candidates is
represented by the set of tagged (argument datum, expression code)
pairs in the next available sort; more general return kinds are
encoded by iterating this same graph representation. Products and
finite records of lower sorts are lifted by the fixed tagged injections.
In the actual graded syntax, AllowedKind g K means K is one of
K_0=*, K_(j+1)=K_j -> *, with j<=g. Thus functions on K_j data
return proper candidates. They are sets of pairs (argument datum,
expression code), encoded at E_(j+2) using the fixed numeric tagging
of E_(j+1). Their total/extensional condition is a formula at those
same available sorts. The maximum data sort is precisely E_(g+1).
For example proper candidates require E_1, families on proper
candidates require E_2, and families on those families require E_3.
Ordinary term arrows are candidate subsets of numbers; they do
not create another kind of semantic family.

All comprehension here is at the relevant existing sort, with
parameters and quantifiers at sorts at most E_(g+1). A universal
candidate is defined by a formula universally quantifying over
admitted data of the given kind; its output is a subset of numbers,
not a new sort above the domain. Semantic interpretation of a type is
by recursion on its **fixed external finite syntax**. Function-kind
abstraction forms the family for the fixed body by comprehension;
application is readback of a section of that family. Type-level
substitution and conversion invariance follow by induction on the
fixed type/typing derivation. There is no truth predicate for all type
codes and no grade-unbounded simultaneous interpretation. In particular
the universal condition is the membership formula (forall H of kind K,
t belongs to the candidate of the fixed body at H); it is not necessary
to first form a separate function graph of the body on all grade-g
arguments. Such a graph would require E_(g+2) in the maximal case.
The formula is defined directly by the fixed body recursion and
comprehended into a subset of numbers.

For a fixed pure typed derivation, substitute arbitrary candidate
realizers for its free term variables. Induction on the derivation
proves that the erased substituted expression is in its interpreted
result candidate. Variables are immediate; application uses the
arrow condition. For abstraction, test an arbitrary expression
realizing the domain, apply the induction hypothesis to the
extended substitution and use beta-saturation. Type abstraction tests
arbitrary admissible semantic data, and the erased term is unchanged.
Type application specializes precisely this universal condition;
the erasure is again unchanged. The conversion rule is the type
substitution/conversion lemma above. This argument never evaluates a
term or chooses a normalization result. Church numeral membership
at the polymorphic numerical type follows by internal induction on n:
arbitrary X, arbitrary f:X=>X, arbitrary x:X. The resulting raw
iterate f^n(x) belongs to X. In particular, the argument works for
all internal n, not only the standard numerals.

## 3. Least ground candidate and direct well-order proof

Let G be the intersection of all subsets of raw expression codes
closed under equation transport and the inert order constructors.
The indexed closure condition on a subset C is
  (forall n, f nu(n) in C) -> S(f) in C.
It is positive in C and uses only numerical quantification.
Include 0,1 and the input parameters. Comprehension gives G at E_1;
each closure rule holds by considering an arbitrary closed subset C.
Every defined closed predicate contains G. The primitive expressions
realize their indicated types in this interpretation, in particular
the indexed operator realizes (N=>I)=>I by Church numeral membership
and the indexed closure rule. The previous fundamental lemma therefore
puts every fixed closed pure order formation, with the prescribed
input parameters, in G.

First prove the predilator laws on every coded *linear* input,
whether or not it is well-founded. Let Q_lin(e) assert that its
admitted positions have a strict linear order. The same head
readback makes Q_lin saturated. All ground constructors preserve
this property: in a sum use the summand tag; in a product compare
primary coordinate and then secondary; words use the first differing
letter or proper prefix; indexed sums use the natural-number index.
An induction on finite word lengths verifies trichotomy and
transitivity of the lexicographic comparison (the sorted subset is
a restriction of this linear order). The base parameters are coded
linear orders by hypothesis. Therefore Q_lin is closed, so contains G.
This provides strict comparison irrespective of well-foundedness;
the finite support range and increasing-map reflection below also
use only linearity and finite positions.

Now, for well-ordered input, define Q(e) to mean that the above numerical position domain,
with the stated structural comparison, is a strict well-order. This
is a formula of the source set language (quantification over descending
sequences or subsets of numerical codes), so Q is itself an available
subset of numbers. The exact syntactic readback proves Q saturated.
It contains 0,1 and the input parameters (assuming each X_i is a
well-order). It is closed under sum and product: in any decreasing
sequence the primary coordinate eventually stabilizes, leaving a
decreasing secondary coordinate. It is closed under omega exponentiation:
the ordinary finite decreasing-word order on a well-order A is
well-founded. One direct proof uses well-founded induction on a
bound a in A to obtain well-foundedness of the words all of whose
letters are <a: a putative descending sequence beginning in a
nonempty word with leading letter b eventually has a constant
leading letter and constant finite multiplicity of that letter;
its remaining tails are smaller words with letters <b. The
induction hypothesis rules them out. If the leading letters never
stabilized, they themselves would contain an infinite descending
subsequence, selected by least numerical indices. The same argument
without a prescribed bound uses the leading letter of the initial
word. No ordinal-valued evaluation is required. Finally for S(f),
if every f nu(n) has Q, an infinite decreasing sequence would have an
eventually constant numerical index and then be a decreasing
sequence in one such operand. All these least-index selections and
finite tails exist by arithmetical comprehension; the induction
uses only available set predicates. Hence Q is closed, and G subset Q.

This proves the upper directly, including arbitrary input order X.
For the actual external grade and budget the finite typed stage term
and pure formation derivation are fixed finite objects. Apply the
fundamental lemma, then Q; append the finite separators and omega
block by the same constructors. Finite supports are precisely the
input positions occurring in the finite address tree, with repetitions
removed and ordered by X. Relabel them along an increasing map. Its
action preserves and reflects membership, by transporting the same
equations and position certificates, and preserves and reflects
every comparison, by the exact structural rules at the first
differing coordinate. Every position is reconstructed from its
finite support. Hence this is the same effective finite-support
dilator on arbitrary inputs, and the ordinary Bachmann–Howard
well-foundedness theorem for a dilator is available in Pi^1_1-CA_0,
hence in Z_(g+2). The resulting collapse proof uses that theorem
on this independently justified functor, not a rank assigned to an
execution tree. The external finite prefix is fixed throughout:
the above induction on the fixed typed derivation is not a source
truth/normalization assertion simultaneously over arbitrarily large
budgets. The strict upper below the theory norm follows by adjoining
one further ordinal element using the same source proof.

## 4. Numerical presentation and exact lower transfer

Use ordinary finite-tree codes for equation and position
certificates, including their finite raw expression subtrees. The
equation verifier computes the endpoints of each derivation and
checks equality at transitivity joins, local congruence and
substitution steps. Address verification computes the root and bare
address of each node and checks its local operand equations, index,
and the finite word order condition. It is a primitive-recursive
algorithm: process codes of proper subtrees in increasing numerical
order by bounded course recursion, storing outputs in a finite
course table. For a beta edge its endpoints are computed by
capture-free substitution, itself primitive recursive by finite
syntax recursion with depth; if this requires an output larger than
the input code it is still finite course recursion with PR table
extension. For an address node the explicit operand/root expression
is read from the equation receipt; children's computed roots must
match the indicated operands. This bottom-up formulation is
equivalent to the top-down executable read by induction on the
receipt tree. It avoids recursing along arbitrary unbounded
converted expressions. Church numeral formation is primitive
recursion. Thus even receipt rejection and equality of returned
bare codes are PR. The equation relation itself need not be
decidable.

Choose as the name of an admitted bare address its *least* accepted
numerical receipt. On a prospective receipt n, minimality is a
bounded check against m<n, so legality is PR; the admitted names
are in bijection with the bare positions. Compare legal receipts
by their decoded bare positions. If a total order on N is
required, pad illegal codes first in ordinary numerical order.
This padding contributes at most omega and must be counted; do
not identify that padded order with the bare order unless the
additional order-type argument is supplied. The original finite
trace alphabet itself has exactly the original order with no
padding change. For the actual collapsed numerical master order
use the same original stage tags and support comparison, admitting
the finite receipt witnesses; undecorated legality can be
enumerated effectively and recoded by the preceding least-receipt
scheme. On canonical receipts the support relabeling decodes the bare address, relabels its finitely many input positions, and enumerates the finite equation/position receipts to find the least receipt returning that new bare address. The structural relabeling lemma proves this search terminates on every admitted input. This is a recursive effective functor map, not asserted PR, and it does not call a term evaluator. The coded predilator has PR comparison and canonical receipt legality on finite inputs; its support and relabeling operations are effective on the admitted domain. Alternatively keep the original already PR padded
presentation if its existing object legality proof is desired.
There is no assertion that erasing the certificate leaves a PR
legality test merely because the certificate verifier is PR.

Exact alphabet bridge: for every k and actual open stage, a legacy
value with its actual ShapeMeaning admits bare address x iff a
finite independent equational position p exists with legacy(p)=x.
The forward comparison quotes the original finite algebraic
evaluation derivation into beta equations; the reverse uses the
unique inert-head readback and finite position induction. The
ground generated property excludes a bare function abstraction
being mistaken for an order, and excludes the special legacy
parameter marker being mistaken for a newly generated sum
operator. The primitive comparison is identical (including
product coordinate orientation and exponent word encoding).
Consequently, in the standard host model, the existing finite-support
alphabet and collapse comparison literally coincide on bare names.
This is an exact host comparison, not a theorem about old internal
legacy acceptance in all nonstandard models. The new source proof
uses only its own arithmetically checked receipt alphabet. Retain the
original external stage tags and explicit omega initial block, and
reify only admitted bare addresses; invalid numerical codes follow
the stated new padding convention, not an implicitly inherited
legacy legality claim. Any previously
constructed effective lower embedding can be followed by
enumerating receipt codes until the accepted bare target is
found, then choosing the first one. This search is total on its
admitted domain by the exact alphabet theorem. It is recursive,
not asserted PR; bounded canonical legality is a different
assertion from unbounded reification. No rank or ordinal search
is involved. Retaining external stage tags gives the same initial
cut relation, and the cofinal lower bound on the collapsed
notation is the previous exact physical lower, not a new
surrogate rank. This preserves the original cofinal calibration.

## Checked source boundaries

Intrinsic typed-query layer: EquationalCore -> EquationalCandidates
-> EquationalGround, and EquationalReceipts from Core. Only
syntax, typed formation, type denotation and confluence are imported.

Independent order layer: EquationalGround -> EquationalPositions
-> EquationalPositionReadback -> EquationalWellOrderBase ->
EquationalWellOrderFinite -> EquationalWellOrderPower ->
EquationalOpen. Theorems fundamental, pureGenerated, generatedGood,
purePositionWF, pureOpenPositionWF use no reader or algebraic
evaluator. EquationalDecide and EquationalAddressReceipts give
structural Boolean comparison and exact finite receipts.

Actual aggregate wrapper: EquationalAggregate imports published
OpenAggregateTraversal solely to recover exact existing syntactic
stage and grade/purity derivation (actualOpenGenerated). Its
stageGood, prefixGood, initial inclusion follow from the independent
order layer. This wrapper has a transitive legacy import; the
proof does not call legacy normalization, traversal, rank or WO.
A syntax-only version of the stage generator is obtained by the
existing plain-syntax projection theorem.

Comparison-only branch: EquationalQuote, EquationalGeneratedReadback,
EquationalLegacyAddress, EquationalLegacyLower,
EquationalLegacyReverse, EquationalStageExact. This branch uses
the previous evaluator to establish exact same-target parity, not
to establish generatedGood or stageGood. The actual literal
legacy PR comparison is checked in legacyPRExact.

Numeric layer: EquationalNumericCodec, EquationalNumericOrder,
EquationalNumericLinear. Exact executable Nat receipt codec/read,
canonical minimality/range/uniqueness, linearity and host
WellFounded are kernel checked. The PR course-table compilation of
the *new complete receipt validator* and literal finite-order
source certificates for the new internal proof are paper arguments,
not yet emitted literal PR AST or Stock proof data. The original
calibrated lower and source certificates are independently
existing results and are not inferred from host well-foundedness.

Residual question: the operator language is genuinely finite
syntactic, equational and independent of execution, but it is
typed higher-order, permitting type abstraction and function
arguments at every finite kind. Erasure is useful for comparison
and certificates, not a proof that a fixed first-order scalar
collapsing alphabet suffices. The stronger scalar hierarchy
question remains separate.
