# A uniform third-order proof of well-foundedness

The grade-zero collapse is calibrated to full second-order arithmetic. Its individual finite-weight cuts are provably well-founded at that level. The stronger question is whether the entire grade-zero notation, with no weight bound, has a single well-foundedness proof in the next theory.

**Theorem.** Full third-order arithmetic $Z_3$ proves the well-foundedness of the grade-zero collapsing order $B_0$. The proof uses one class of reals to define a uniform candidate semantics for all finite types, then applies the coded Bachmann–Howard principle to one countable dilator.

The proof below establishes the theorem for the exact deployed comparator.

## Statement and presentation

Let $B_0$ be the finite two-constructor notation with labels and
receipts of `FiniteTrace.LazyFlat.config`.
The underlying executable definitions are:

* `SingleBH.Surface.Term LazyFlat.Label`, with `natural(n)` and
  `psi(label, supports)`;
* `SingleBH.Surface.valid LazyFlat.config 0`;
* `SingleBH.Surface.compare LazyFlat.config`.

Use a canonical numerical coding of finite constructor trees. For example,
use the injective pairing p(i,j)=(i+j)^2+i, null list code 0, nonnull list
code 1+p(head,tail), and a node code 1+p(constructor-tag,field-list).
Use fixed distinct tags within each disjoint syntax category; number
fields are direct natural-number fields. Decode checks arity and the
expected category, and is unique (bounded search inverses of p and strict
subcode recursion). This covers the original `Ty`, `OperatorCertificate.Cert`,
`Label`, `LabelTrace`, `Mark`, `Tag`, `Receipt`, `Term` and any intermediate
finite syntactic constructors. For formulas, the method of tagging is
irrelevant provided the same coding is used for the whole relation. In
particular this is not the earlier one-coordinate raw-mark comparison.

Define the arithmetic predicates V_0(t) and L_0(t,u) using the successful
computation graphs of the above exact validity/comparison algorithms on
this coding (V_0 includes successful decoding). Explicitly

    V_0(t) and V_0(u) and Compare(t,u)=lt

is L_0(t,u); if a code fails decoding, V_0 is false. Computation graphs are
expressed by existential finite evaluation records checking every local
constructor equation. Such graphs are arithmetic, independently of any
truth predicate or higher-order semantic relation. The displayed program
recursions have arithmetic totality proofs: type inference on certificate
size, grade-zero substitution on input type syntax, then the local receipt
verifiers on receipt bounds (and list length), and compare on its explicit
fuel = size(t)+size(u)+1. Legality uses fuel=size(t)+1. Their elementary
arithmetic totality argument does not assert that arbitrary unbounded
structural cost evaluation terminates. The PR numerical checker of the
release, where available, is another presentation via its checked replay;
we do not identify an unrelated PR marker comparator with L_0. The coding
above is a mathematical arithmetic formula specification, not a claimed
already-emitted `PR 2` object for the entire Surface comparator.

We prove the single Z3 sentence

    forall f : real,
      GraphOfTotalFunction(f) ->
      not (forall n, V_0(f(n)) and L_0(f(n+1),f(n))).          (U)

Here a real f codes a graph N→N by numerical pairing. `f(n)` is a
first-order relational abbreviation for its unique value. This is uniform
in every legal term and all actual certificates, without a numerical
weight bound supplied to the theorem or a proof of each fixed term as a
premise. Equivalently pad invalid codes after valid terms in their usual
natural order; the resulting total linear order on N is well-founded in
Z3. The padded relation is arithmetic in the same sense. (U) is about the
deployed domain and its exact comparison, not necessarily the literal
Stock `WO(Formula.formula PRCode)` frontend until that code is constructed.

## 1. Grade-zero erasure and no hidden higher sorts

Project the original long type grammar to base/variable/arrow/quantified
System F types by E(ground)=ground, E(var i)=var i, E(arr a b)=E(a)→E(b),
E(all 0 a)=∀E(a), E(all (j+1) a)=E(a), and E(app j f u)=ground. The
original app head has grade j+1, hence no such head can be activated at
specialization ceiling zero. This is a total syntactic projection of every
native type, not a restriction to terms written in the smaller grammar.

For every renaming R, E(rename R a)=rename_0(R(0),E(a)), by induction on
a. The only nontrivial all case is all 0, where lift agrees with usual
capture-avoiding lift at grade 0; positive binders leave R(0) unchanged.
All app cases are immediate because both projected results are ground.
In particular E(rename(bump j) a)=E(a) for j>0. Direct induction on a
also proves E(inst 0 c x a)=subst_0(c,E(x),E(a)). Ground and variable
clauses are the literal equations of `Aperture.Tier.splice`; arrows use
both IHs, all 0 increases c and raises x, all j>0 leaves c unchanged and
its operand renaming invisible under E. An app can change its operand but
cannot replace its positive-grade head by grade-zero splice, so both
results project to ground. Thus this is capture-avoiding substitution,
not an assumed conversion property.

`OperatorCertificate.infer 0` is the original finite certificate checker.
Induction on successful inference yields the projected typing derivation:
var/lam/app/draw unchanged modulo projected types, gen 0 ordinary value
restriction and quantification, gen j>0 dropped (the projected context is
unchanged), spec necessarily j=0 and projection commutes with its original
instantiation. Application's exact type-equality guards imply projected
equality; we do not demand a converse. The erased source program remains
exactly `OperatorCertificate.source e` and its expression is
`StructuralMajorant.emit` of this program. This induction is purely
arithmetic over finite syntax and can be used without any reflection about
Stock proofs or universal truth. The result is that every admitted source
operator at grade zero is typed by the projected System F+draw rules.

## 2. The good-cost set in second-order arithmetic

First work in Z2. All structural values, costs and family descriptors are
finite codes. Write Eval(t,env,c,v), App(f,x,c,v), Member(H,n,v) for the
existence of a successful fuelled `evaluate`, `applyValue`, `member`
computation, respectively, of `StructuralMajorant.lean`. These are fixed
arithmetic predicates. Successful outputs are unique and persist on
increasing fuel, by simultaneous fuel induction (the iterator case folds
a finite list and uses ordinary number induction). The successful first
fuel is a definable least number. This does not yet assert that every
untyped application succeeds.

Let Phi(S) be the following monotone operator on sets of cost codes:
* one is in Phi(S);
* sum(parts) is in Phi(S) iff every listed member cost is in S;
* applyCosts(H,x) is in Phi(S) iff for all n there are v,c,y with
  Member(H,n,v), App(v,x,c,y), and c in S.

Here all codes have their fixed correct syntax categories. This is exactly
the `GoodCost` constructors of LazyAlignment (their functions fm,fa,fv,yv,
cost are obtained by definable least successful computations). There is no
zero or arbitrary root constructor in this inductive set. A root descriptor
is handled separately after its typed evaluation. The least Phi-closed
set K exists by impredicative *second-order* comprehension:

    K(c) iff for every S⊆N, (Phi(S)⊆S -> c∈S).

K is closed by monotonicity, and least by definition. Phi(K) is also
closed, by Phi(Phi(K))⊆Phi(K). Therefore Phi(K)=K, and the displayed
clauses give inversion for members of K. No stage iteration, countable
choice, uncountable set or stronger ambient inductive type is involved.
If a set P is Phi-closed, K⊆P: this is the exact induction rule needed
below.

For a cost c, define its finite incidence positions over a coded linear
order X as follows. At each finite sum choose a legal fixed summand index.
At an applyCosts family choose a finite strictly increasing list of
points of X, of length n; use the unique first-successful evaluation of
Member(H,n,v) and App(v,x,c',y) to choose its child c'. The path ends at one.
Compare by the first unequal tag, fixed numeric indices or list length
then its lexicographic X-order. Every path has the full finite incidence
support, the union of its lists. Store receipt fuel if desired; at any
path all these records are fixed by the chosen indices. Thus the domain,
comparison and receipt legality are arithmetic relative to X. Each element
has a unique canonical trace, with the ordered union of its supports and
each list represented by indices in it. The image of an embedding j:X→Y is
exactly the paths supported in its image: map every list point and use the
inverse on its finite support; selected cost depends only on list length,
not their values. This verifies functoriality and exact support-image
property. Canonical least-fuel data are the same in source and target.

Let P(c) be the assertion that for every countable well-order X the
position order just defined is a well-order. It is a single second-order
formula using the arithmetic path and comparison predicates. By full
comprehension P is a set of numerical cost codes. It is Phi-closed:
one has one position; any sum of finitely many good components has a
well-order; a family satisfying the Phi premise decomposes as

    sum over n<ω of (Inc_n(X) lexicographically followed by Pos(c_n,X)).

Inc_n(X) is the lex order of increasing n-lists from X; it is a suborder
of X^n. Finite lexicographic powers of a countable well-order are
well-ordered, by arithmetic induction n and the usual eventually constant
first-coordinate proof. For any infinite descent in the displayed sum the
nonincreasing numerical length eventually stabilizes; then the first
coordinate in Inc_n(X) eventually stabilizes, leaving a descending
sequence in Pos(c_n,X), a contradiction. Least stabilization indices and
projected sequence graphs exist by arithmetic/second-order comprehension.
All c_n are uniquely determined arithmetic outputs given the membership
and application evidence. No choice of a sequence of reals is required.
The proof also verifies linearity (uniqueness of successful least receipts
and prefix-free leaves); missing children are simply absent. Hence K⊆P.

This strengthens the ordinary cost predicate to the exact finite-support
well-order-preservation statement, and ensures all family selectors exist
at the relevant cost nodes. In particular, no assertion of uniform
well-foundedness of arbitrary partial untyped cost trees is being used.

## 3. Candidates and uniform semantic table in Z3

A candidate U is a set of recognized finite value codes such that

    forall H, (forall n, exists v, Member(H,n,v) and v∈U)
                 -> join(H)∈U.

The full set V of recognized values is a candidate, as are intersections
of arbitrary definable collections of candidates (including empty
collections, where we take V). For U,W candidates, let U⇒W consist of
recognized f such that for every x∈U there are c∈K,y∈W with
App(f,x,c,y). This is a candidate: whenever member(H,n) is total with
all values f_n∈U⇒W, all App(f_n,x) exist, return costs in K, and yield
values in W. The family cost is in K by closure; the return join
ApplyResults(H,x) is in W by member equation and W's join condition.
Application of join(H) returns exactly the concatenation of this family
cost and one, and exactly this returned join. A sum closure of K
therefore gives membership in the arrow candidate. V, arrow, and
intersection membership are fixed second-order formulas, with numerical
syntax parameters and the single fixed real K. No unrestricted universe
of higher-type candidate functions is needed at grade zero.

We now use *one* additional sort. A finite dictionary of candidates is
encoded by a real D. Its length has a unique number marker, its payload
is a finite sequence of sections (each section a candidate). For example
D contains p(0,length), plus p(i+1,v) for v in the ith row, and no other
pairs. Treat missing indices as V. Quantify over all such canonical finite
lists, including length zero. Section extraction, push of a candidate,
and finite renaming of parameter rows are defined by second-order
comprehension. Equality of dictionaries for interpreting a type means
extensional equality on every relevant free index; trailing default rows
can be ignored. One could equivalently allow arbitrary sequence of
candidate reals (encoded as one real), but a finite list suffices and
avoids invoking comprehension for any countable choice of sets.

The semantic membership relation is a class of reals. Encode a triple
(t,D,v) by a real with unique numerical metadata marker for `(t,v)` in
tag 0, and a copy of D in tag 1. Pair coding makes this injection
extensional. The class table has domain exactly canonical triples with
projected type t, candidate dictionary D and recognized value v. All
class membership assertions below mean membership of this real.

For d∈N, let Table(d,T) assert that T contains only such triples with
type depth at most d and satisfies these clauses at every such type:

    M_T(ground,D,v) iff v∈V;
    M_T(var i,D,v) iff v∈D_i (or V when out of range);
    M_T(a→b,D,f) iff f∈V and
        forall x∈V, M_T(a,D,x) ->
            exists c∈K,y∈V, App(f,x,c,y) and M_T(b,D,y);
    M_T(∀a,D,v) iff v∈V and
        forall candidate U, M_T(a,push(U,D),v).

The constructor pattern, bounded type depth, and finite list metadata
are arithmetic. `forall candidate U` quantifies over reals, not classes.
The table assertion has class parameter T but one fixed formula; its
clauses mention smaller depth. Every code of type depth 0 is ground or
variable, for which class comprehension gives Table(0,T). Given
Table(d,T), define T' by class comprehension: retain its entries of depth
≤d and add all canonical triples of depth d+1 satisfying the appropriate
clause using the smaller inputs in T. Since the smaller subtypes lie at
depth≤d, T' satisfies Table(d+1,T'). Consequently full number induction
on the formula `exists T(class), Table(d,T)` proves existence for every
d. This induction is permitted by full third-order induction (or by
comprehending the set of d satisfying that formula and applying ordinary
set induction, since unrestricted arithmetic-sort comprehension is
available). The construction does not require a choice function on
classes.

Uniqueness is by full number induction on depth using extensionality:
Table(d,T) and Table(d,U) agree at all depths≤d. More generally restriction
of a depth-e table to d≤e is the unique depth-d table, by the same
argument. Now define one class M of all canonical triples by class
comprehension

    M(t,D,v) iff exists d and T(class),
                    depth(t)≤d and Table(d,T) and M_T(t,D,v).

Existence/uniqueness/coherence imply that M satisfies all four clauses
uniformly, with no reference to a d once M has been constructed. This is
a single application of impredicative class comprehension. The real
sections M(t,D,-) exist separately by second-order comprehension with
class parameter M. Each section is a candidate by uniform number
induction on type depth: V and dictionary entries are candidates, arrow
closure and intersections were proved above. The uniform recursion uses
only class comprehension and real quantifiers and does not assert a
truth predicate for full Z3 syntax. In fact M is a semantic relation for
a fixed finite computational type grammar; only its table is a class.

Dictionary renaming and simultaneous substitution are verified by type
induction on the four clauses. For ordinary System F substitution the
explicit formula is

    M(subst(c,s,a),D,v) iff M(a,insert(c,M(s,D,-),D),v),

where insertion adds the substituted candidate row at c, shifting later
indices; s is a type in the smaller dictionary after deletion of c.
For the variable case i=c the left section is precisely the inserted
row, i<c or i>c uses the unchanged/shifted index. Arrows follow by both
IHs and the fixed App and K predicates. At forall the valuation gains an
arbitrary candidate U at index zero and the cut increases to c+1; the
operand is renamed by ordinary bump. The renaming equality shows that
interpreting that lifted operand in push(U,D) gives the same candidate
as s in D, so the two insert/push dictionaries have identical relevant
rows. Thus both displayed predicates quantify over exactly the same U.
The renaming equality itself follows by type induction, with the forall
case using the lifted renaming fixing zero. Missing finite-list rows are
handled by V; all claims may equivalently be made with dictionaries long
enough for the finite type being considered. Together with the syntactic
projection in §1 these lemmas handle every actual grade-zero inference,
including positive-gen hidden in type annotations and substitution into
inactive positive app operands. No additional conversion principle of
the source is presumed.

## 4. Uniform fundamental theorem

With M and K fixed as above, prove the following one assertion by number
induction on the size of the finite native certificate (or its projected
typing proof). For every successful `infer 0 Γ e = a`, every canonical
candidate dictionary D, and every compatible finite structural environment
env (each entry belongs to the M interpretation of its projected type),
there exist c∈K and v with

    Eval(emit(source(e)),env,c,v) and M(E(a),D,v).

Define compatibility only for the syntactically free term-variable
indices of source(e): for each of them, infer's context index exists and
the actual env entry is in its M section. This finite set of free indices
is defined by recursion, with lambda deleting index zero and decreasing
other indices by one. The arithmetic scope lemma follows directly from
successful infer. It is a stronger induction statement than demanding
all context entries, and avoids any missing-value assumption for
captured contexts. Evaluating a lambda captures the prefix of env of
length width(body)-1; this includes every free body index other than zero
after shifting. Extending that exact prefix by an actual argument
therefore satisfies body compatibility at every relevant index,
including zero if it is used. The body IH applies with this captured
environment and the original extended typing context; unused entries
need not be supplied. Gen and spec preserve the free-index set.
Number induction quantifies over all dictionaries, contexts and
compatible finite environments in one fixed formula; no external
induction over standard finite derivations is used.

Var returns a compatible entry at cost one. Lambda returns a captured
closure at cost one. For an arbitrary argument from its domain candidate,
extend the captured environment by the argument (and retain precisely
the required old entries), invoke the body IH and wrap its good cost
with the closure administrative singleton. The corresponding arrow
condition holds by the exact apply-closure equation. App invokes both IHs
and then the arrow condition and uses the exact cost sum
[call,one,arg,one,function,one].

Draw has the exact native type N=∀X.((X→X)→(X→X)). For every candidate U
and f∈U⇒U, iter n f applied to any x∈U returns a U-value at a K-cost, by
number induction on n over the finite fold, using arrow membership and
sum closure plus the exact administrative costs. Therefore num n belongs
to the universal numeral candidate for every n (its application returns
the corresponding iter action at cost one). The actual draw value is
join(AllNumerals) and it belongs to the candidate by join closure; its
cost is one. Finite folds can use one sufficiently large evaluation
fuel by persistence and the maximum of finitely many first successful
bounds; arithmetic induction supplies such bounds.

Gen0 applies the IH under push(U,D) for each candidate U, and projected
context compatibility holds by renaming invariance (the original
inference uses bump 0). To get one output cost/value for all U, take the
IH for the default candidate V to obtain c,v, then use uniqueness of
Eval to identify the output for every U with c,v. This is logical
uniqueness, not choice over all U. Thus v belongs to the intersection.
Gen j>0 uses the same projected dictionary and context unchanged. Spec
must be at 0; apply IH then the forall clause with the interpreted
operand's candidate, and use the substitution equality. Any equality
guards in inferred application types are literal equalities of projected
syntax. This covers the actual certificate grammar, including arbitrary
numerical binder annotations, not only certs extracted from closed
source proofs.

For empty context take the empty dictionary and environment, obtaining
a K-good successful evaluation of every operator admitted at grade 0.
Since K⊆P, every structural eager root `root(emit(source e),[])` has a
well-ordered finite-support position order at every countable well-order
X. In particular this is uniform over all numerical e. The theorem is
proved in Z3 with exactly one class M; its conclusion about successful
costs and well-orders is a second-order formula. The proof does not
assert that Z2 has M or proves this *uniform* theorem; only each fixed
source typing derivation's semantic formula is available in Z2.

## 5. Exact lazy label order and its uniform dilator code

The relevant published implementation is `LazyFlat.legal g 0 a n` with
`config.legal`; it uses the admitted finite certificate e, path tags and
local receipts, not precomputed ordinals. For each admitted e, §4 gives
a successful eager evaluation and K-good cost c. The original
`LazyAlignment.GoodCost` has the three clauses of K, and
`LazyAlignment.Aligned` is an arithmetic relation: each of its finite
constructor cases witnesses the exact successful evaluate/apply/verify
records. Its root case aligns the lazy root with the finite sum [one,c].
The key local lemma `syncedChildren` is proved from these clauses by
case analysis: a lazy child at i exists exactly when the aligned eager
summand/child at i exists, their first receipts are unique, and they
remain aligned with a K-good child. In the family case use K=Phi(K)
to obtain the uniquely determined member/application records and good
child; in the iterator case use its finite fold to match the item at
2(n-j)-1, the even administrative singletons, and the two boundary
singletons. The eager/lazy head first-receipt uniqueness is arithmetic
by their deterministic bounded receipt machine. These case proofs are
the same as the published `iteratorSynced` and `syncedChildren`, with
uses of the Lean inductive `GoodCost` constructors interpreted by
K=Phi(K). No induction over an uncountable tree is needed. Induction on
a finite tag path then proves `domainIso`/`rootCoveredIso` inside Z3:
a valid lazy path at the root's branch 1 has exactly the eager path
under branch 0 with the same later tags, and vice versa, with exact
incidence coverage. The lazy root's branch 0 is the single extra initial
stop. Thus its position domain is a well-order whenever the eager cost
domain is, for *every* countable well-order X. This is the exact covered
path adapter, not an assumption of equality of ranks or a proof about
an older history order.

Receipt equality is essential: `LazyFlat.traceCanonical` proves on
identical tag paths the exact path receipts and terminal leaf receipt
are unique. Its proof is induction on finite path length, using the
arithmetic deterministic `nextUnique` and `leafUnique`; equality of
same-index choices forces the same receipts and child, and the IH
finishes. It also holds after incidence transport: comparing two finite
labels after inserting their support sets into one union gives canonical
identical tags iff the corresponding actual paths agree; then the
original receipt uniqueness applies to that common path. Weight/typing
operator labels are canonical too: equality of `OperatorCertificate.tokens`
forces equality of Cert, by the original `parse`/`parseTy` round-trip
induction (`tokensInjective`). These proofs are arithmetic inductions
on finite coded syntax. They justify retaining the literal receipt
fields in the domain while ignoring them in `rawCmp` because accepted
labels cannot differ there when all compared fields agree.

Use exactly the finite support presentation of LazyFlat.legal: for a
label with support length n every incidence-list index is <n, each
such list is increasing, every index 0,...,n-1 is used, and all
`next`/`leaf` receipts check. Endpoints have empty support. For an
arbitrary finite order m, a coded element of F0(m) is either a natural
constant c_i, an operator endpoint, or (label, increasing support subset
of m) where the label's support has exactly its cardinality and checks.
Map a finite embedding pointwise on that support subset. The label is
unchanged; coverage gives exact support image and unique re-representation
in its own support, and comparison is preserved because only the
incidence order cross-comparison changes, coherently with the embedding.
For clarity, the order on coded elements of F0(n) is obtained by
expanding each incidence index to its actual point in the increasing
support subset of n. At a family node the index sequence comparison
becomes the length-then-lex order of its actual finite increasing lists.
At any fixed node the index order is numerical. If two accepted paths
have a common prefix in these expanded tags, then their selected
numerical child indices agree at each prefix; determinism of next and
receipt uniqueness give identical descriptors and receipts there. Thus
each path's comparison agrees with ordinary lexicographic order over
the ordered alphabet of the expanded tags (the code's fixed/indices
cross-tag distinction orders fixed first; valid siblings at one node
in fact share a tag kind). Their distinct terminal leaves cannot be
proper prefixes of other accepted leaves, since leaf and successor are
mutually exclusive for a given cost and the unique possible receipts.
Lexicographic comparison is a linear order: by the first unequal
coordinate (or prefix if applicable), totality and asymmetry follow
from the alphabet order; for three words the earlier of the two first
unequal coordinates gives the strict inequality by transitivity of
that alphabet. Length-then-lex and fixed indices are linear by finite
list induction. If expanded paths compare equal, they are identical;
coverage says both support subsets equal the ordered union of these
actual points, hence their incidence indices are equal. Then
LazyFlat.traceCanonical gives equality of all receipts/last. Operator
endpoints have unique empty support, constants compare by their number,
and the outer ordered sum compares weight then tokens; the finite
parser injectivity theorem makes equality of the latter exactly
certificate equality. This proves linearity on the literal coded
elements, not merely a quotient of equal-looking traces.

For an embedding j:n→m, map the support subset pointwise and keep the
label/receipt data. Incidence indices are positions in the increasing
support subset, so remain unchanged and legal. Expanding the labels
into actual points applies j to each list. All comparisons are
preserved/reflected by j: length and fixed indices unchanged, and each
lexicographic comparison uses only relative point order. Identity and
composition are exact list-map identities; support naturality is
support(j·element)=j[support(element)]. The image consists of just
those elements with support included in j[n], since the finite inverse
recovers its unique increasing support subset in n and leaves the
same canonically checked label in place. This covers both constants
and terminal labels with empty support. In particular the full-support
trace representation and its reconstruction by applying inclusion of
the support into n are exact, which is the normalization requirement in
Freund's coded predilator definition.

All these operations are arithmetically defined on numerical finite order
codes, so one real coding their graphs exists by full second-order
comprehension. The `T_n` of Freund's coded predilator is precisely this
finite-order evaluation F0(n), with embeddings and support maps as
above. Its full-support trace pairs reconstruct the same F0(X) for every
countable X by finite support transport, not an approximate embedding of
the syntax.

The order of distinct operators is `(weight, canonical tokens)`, exactly
`LazyFlat.weight` and the weight wrapper around `rawCmp`. Each weight
bounds every numeric field and the number of constructor nodes, so
there are finitely many certificates of any given weight. This finiteness
is an arithmetic theorem by bounding code size (token length ≤ fixed
multiple of weight, every token ≤ max(weight,constant tag)). Weight
includes actual specialization grade, though at 0 it is zero. Hence the
admitted operator index order is a well-order: in any hypothetically
descending infinite sequence the weight eventually stabilizes, and then
a finite set cannot support infinite strict descent (arithmetic induction
on the bound). For any countable well-order X, each summand of

    F0(X)=ω + Σ_{admitted grade-0 e} (D_e^lazy(X)+1)

is a well-order by §4 and the exact path adapter. A descending sequence
in this sum eventually stays in one fixed summand, because the index
order is well-founded; if its index never stabilizes, the least later
strict change at each stage is arithmetically definable from the sequence,
yielding an infinite descending index sequence. As before no choice of
component witnesses is needed. Thus Z3 proves in one statement that the
real coding F0 is a coded dilator, i.e. a predilator preserving all
countable well-orders. This is the uniform strengthening absent from the
fixed-operator Z2 upper argument. It is not necessary to construct a
well-order of all higher-grade operators simultaneously.

## 6. Apply the existing BH well-ordering principle internally

Anton Freund, *Computable Aspects of the Bachmann–Howard Principle*,
[arXiv:1809.06774v3](https://arxiv.org/pdf/1809.06774v3), Def. 4.1,
Thms. 4.3, 4.5, 4.6 gives a second-order coded notation theta(T)
for each coded predilator T, such that Pi^1_1 comprehension is equivalent
over RCA0 to well-foundedness of the notation whenever T is a coded
dilator. The proof is in the second-order language, so it
is a theorem of Pi^1_1-CA0 and of Z3's second-order part: the arithmetic
and number/set induction axioms are subsumed, and its comprehension
instances are available literally in the Stock finite-order language at
sort .nat. Consequently we may use its universally quantified coded
version with the just-constructed real F0, not merely appeal to a
metatheoretic existence assertion about each fixed standard T. In
particular the use of the third sort was to establish the antecedent
``F0 is a dilator'' uniformly, not to add a stronger BH axiom.

For exact correspondence, let T be the real constructed in §5. Translate
each `Surface.natural n` to the empty-support collapse of the constant
c_n in Freund's term syntax, and each `Surface.psi(l,xs)` to Freund's
collapse with the same full-support trace l and recursively translated
support list. The constant c_n is a legitimate full-support trace over
0, and l is a genuine F0 trace over precisely its support count by
LazyFlat.legal and coverage. This is a computable map on finite terms,
encoded by arithmetic/recursive comprehension.

Use simultaneous induction on total term sizes to prove that all legal
surface terms map into the legal Freund term domain, comparisons are
preserved and reflected, and comparator equality matches interpreted
term equality. Use one natural-number induction stabilizing the two assertions:
all legal terms of size at most N translate to valid Freund terms, and
all pairs of legal terms of combined size at most N compare in exactly
the same way. For a new single term of size N, each support has smaller
size and every pair of consecutive occurrences has combined size less
than N, as the size of a psi term is one plus the sum of all its
subterm sizes. So the literal strictInc adjacent-comparison test gives
a strictly increasing list of valid Freund terms, and transitivity of
the known Freund order implies all-pairs increasing as required for
its finite support set. The same argument covers repeated occurrences
(two equal occurrences would fail the comparator). This establishes
domain membership before processing pair comparisons. In the pair step
each whole term has strictly smaller size than the combined size;
recursing on one or both supports decreases that size. Thus legality
of translations is already established and every necessary support
comparison invokes a smaller-pair induction hypothesis, rather than
assuming deployed comparison transitivity in advance. Both surface and Freund comparison
have identical support domination clauses: x below-or-equal some support
of y forces x<y; y below-or-equal some support of x forces y<x; if neither
fires, compare the underlying functor arguments, i.e. constants or
(weight,tokens,tag paths using actual support-cross comparisons), exactly
§5. Under the induction hypothesis for both support comparisons, the
canonical Freund terms have these same clauses by Def.4.1; both clauses
cannot fire together because the Freund terms are already linearly
ordered and their subterms lie below them (Thm.4.3). For mixed natural/psi
cases the constant has empty support and its functor argument strictly
precedes any nonconstant one, so is smaller; natural/natural comparison
is ordinary numerical order. Comparison equality of labels uses the
canonical receipts/tokens from §5. Thus the map preserves and reflects
the exact deployed legal comparator, including all permitted support
trees, not merely the embedded omega supports used in the operational
compiler. In fact the map is onto the corresponding coded Freund
notation, by canonical full-support traces, but an embedding suffices.
The finite induction uses only arithmetic reasoning with the coded T
and its canonical comparisons as real parameters. The compare fuel is
size(a)+size(b)+1, so every recursive support comparison has strictly
smaller size and enough remaining fuel, as in the deployed equations.

The computable BH principle yields WO(theta(T)) in Z3. A descending
sequence as in (U) would map pointwise to a descending sequence in
that order, whose graph is available by comprehension from the given
sequence and the recursive term translation. This proves (U).

Alternatively one may use all weight-finite initial cuts uniformly:
the same proof of §3 through §5 establishes every F_(0,n) a dilator and
Freund gives their well-founded collapses uniformly in n. The published
`SingleBH.Config.cutoff` is a finite-size arithmetic induction proving
that terms of label level≤n form an initial segment; a descending chain
is confined below the first term's level. This is a second route to
(U) with exactly the same uniform semantic table, not a claim that the
external schema of individual Z2 fixed-cut proofs is sufficient.

## Formalization and numerical presentation

The [Lean grade-zero projection](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Structural/GradeZeroProjection.lean) proves that every accepted certificate at specialization ceiling zero can be projected onto System F type syntax, preserving its actual executable source and its projected inferred type. The endpoint `FiniteTrace.GradeZeroProjection.certErasure` combines these facts. All nine reported theorems pass strict Lean 4.36 replay with standard axioms only.

The uniform candidate-table and coded Bachmann–Howard argument above is a mathematical proof in $Z_3$. It is not an emitted Stock proof tree. The [primitive-recursive presentation](uniform-z3-pr-presentation.md) gives an exact order-isomorphic presentation using canonical finite transcripts. It separates an arithmetic relation's computability from the resource bounds of its uncertified raw encoding; no literal `PR 2` constructor program is emitted for the entire arbitrary-support Surface comparator.

The older graph history orders and the source-marker comparator are different orders; neither is substituted for $B_0$ in this theorem.
