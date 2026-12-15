# A first-order floor for the graded physical clock

The ordinal calibration is a paper proof. The runtime is the one in
[ApertureGraded.lean](../core/src/ApertureGraded.lean); the [checked part](README.md)
covers the restricted transition and safety argument.
The separate [Cantor adapter](../pa-e0-compat/) checks an ordered lower
comparison using a direct ground-gate ladder. It is not a formalization
of the arithmetic proof extraction in §§1–4 or the compiler in §6. This note identifies
a restriction **below** grade 0. It is not obtained by deleting the
set quantifiers of a second-order well-ordering formula.

Fix T₀=1 and T_{n+1}=ω^{T_n}. Use natural-number sequences throughout.
Here are the claims, in ordinary metamathematics.

* Let E range over primitive recursive strict linear orders on all
  natural numbers with one first-order PA(P) proof of TI_E(P) as in §1.
  The supremum of their order types is ε₀.
* At the new floor the suprema over fixed guards d of physical tree
  ranks, prompt-only ranks (as in §2), and physical KB order types
  are each ε₀. Their increasing ordinal sum in guard order also has
  type ε₀. This is not equality inside a fixed block.
* More strongly take any one such proof, form the first-failure proof
  specified below, convert it to the indicated sequent presentation and
  count c cut-depth sweeps including atomic cuts. At guard d=c+6 a
  finite arrow script has numerical rank T_{c+2} strictly above E.
  There is an effective ordered prefix expansion of the *actual*
  first-failure tree of E in that physical block. It uses a restricted
  guide with increasing, prefix-dependent recoding of the numerical
  answers. This is not an assertion that one unchanged digit, or a
  single unconstrained run of the entire board, implements E.

## 1. The convention on PA proofs

Use classical first-order PA in a definitional extension by primitive
recursive functions and relations. No predicate or function variables
are quantified in the object theory. Add a free unary relation symbol
P and allow induction on every formula of the enlarged language, with
number parameters. For a binary PR test E, in the direction y E x,
the requirement is one finite derivation of

    ∀x ((∀y (y E x → P(y))) → P(x))  →  ∀x P(x).

Equivalently, by replacing P by its complement, every inhabited P
has an E-minimal element. Minimal is least in a strict linear order;
we require linearity externally, not a PA proof of it. For the
concrete K_d below, the arithmetic comparison laws hold internally
and our proof directly gives a least element.
Proof uniformity is part of this convention. A proof specializes
effectively to any arithmetical formula with number parameters by
capture-free substitution into the whole derivation, including its
induction formulas. More generally the substitution can use any new
predicates for which induction is available. PA(P) is conservative on
the original arithmetic language: substitute the always-false formula.
PR definitions too can be read by their usual total functional graphs
proved in PA by induction on the primitive recursive definition. Thus
this is ordinary schematic use of PA, not a new set-comprehension rule.
We do **not** claim that having separate proofs for all externally
listed arithmetical substitutions gives such a single proof.

An equivalent source interface uses a fresh binary predicate F for
the graph of an arbitrary unary number function. Assume totality and
functionality; induction allows F. Add a definitional predicate B via

    F(i,x) ∧ F(Si,y) → (B(i) ↔ ¬ y E x).

These universal clauses are a definition given total functionality.
Induction allowing B is harmless. All extra theories are conservative
on old sentences (use the constant-zero graph and its corresponding
B). There are no functionals, no choice scheme, and no recursion on
predicates. The target is simply

    ∃i B(i).

Indeed specialize the TI proof to P(x) ≡ ∀i ¬F(i,x).
If no B, any occurrence of x has an E-smaller next value, proving
progressiveness, but the value at 0 occurs. Conversely in PA(P)
suppose P progressive and take a counterexample. Pick the numerically
least counterexample initially, then the numerically least E-smaller
counterexample at each step. Each choice exists by the least-number
principle (induction in the language with P). The formula for F(i,x)
asserts existence of a coded length i+1 sequence obeying these least
choices, with final value x. Induction proves existence by adjoining
one more number and uniqueness by agreement of the choices. Only
coding of finite sequences and induction with P enter here. Replacing
F and B throughout the first-failure proof yields a contradiction.
We will use relational F precisely so that arithmetic terms never
contain an oracle application.

## 2. The arrow-only physical block

Use the literal start (.run .dot [.launch]), stack, boxes, guards,
calls, observe, ask, num, iter and loop of Graded.step. Fix d. Keep the
numerical launch (it chooses the build allowance, not a future play).
Keep all digits of Build at allowance 0. At positive allowance use
the original residues mod 5 for Pick, Bind, Feed. On residues 3 and
4 instead use the out-of-range pick at index equal to the pool length.
This consumes the digit and blocks. Thus no Seal or Replay is created.
No Opening, Unseal, Wire, paired or operator constructor, positive
shift or nontrivial link can arise from the start. The remaining
transports use the identity shift, in either direction. One can erase
the unused grade parameter; equivalently take it to be zero and
retain these additional restrictions. The old, unrestricted
grade-zero rules do not describe this floor.

Every operation consumes one physical digit including ignored choices.
No successors exist at blocked and empty-stack states. The empty
history, every genuine prefix and the step that first blocks are all
valid. The physical tree includes all digits. The prompt view may
contract forced, answer-independent operations, retaining Launch,
Build and Ask; on a fixed script retaining Ask alone gives the
numerical dialogue. The lower uses only genuine Asks, the upper counts
even the ignored digits. The full-history order K_d uses the same
coding and comparison as the other grades: on all natural numbers
decode a finite word, put invalid words first by numerical code,
then valid words by extension-first KB, siblings by ordinary digit.
The empty root is present. Test, transition, validity and order are
PR uniformly in d: a bounded iteration over the supplied word and
primitive recursive operations on finite coded lists and boxes,
including structural computation of the observed atom. The dial
changes only two rows in the positive Build menu. There is no type
checker or proof supplied to the comparison.

## 3. PA proves TI for each fixed K_d

This part is a direct arithmetic proof schema, independent of the
proof-to-ordinal argument. Work in PA with a free predicate D on
word codes and induction allowing D. Given a valid history w, its
cone consists of valid words extending w, including w itself.
GoodCone(w) means that either the cone has no D-member or it has
a KB-least D-member. A cone is good if every immediate child cone
is good: choose the numerically least digit with an occupied child
cone if any, otherwise only w itself can contribute. This is the
arithmetical least-number principle, not choice of a sequence of
minima. Write Run(x,k) for goodness of **every** valid w ending at
the indicated state. The analogous assertion for a blocked state
and Run(x,[]) hold immediately. If Run holds at each successor
of a live state it holds there. Everything here is a formula over
numbers with the single parameter D; there is no predicate variable
in the object theory.

For a fixed already written formula Q define

    Good(op,x,Q) := ∀k ((∀y (Q(y) → Run(y,k))) → Run(x,op::k)).
    Ground(u)    := u=endMark ∨ ∃f (u=gate f ∧ ∀x k Run(x,ask f::k)).
    Safe₀(v)     := ∀u (atom(v)=some(0,0,u) → Ground(u)).
    Safe_{h+1}(v):= Safe₀(v) ∧ ∀x (Safe_h(x) → Good(call v,x,Safe_h)).

For fixed d these are finite formula abbreviations through h=d+1.
No truth predicate for varying h is needed. Finite datatype claims
range over well-formed codes, or explicitly use canonical defaults;
in particular no non-identity guard need be included as an operation.
On a well-formed box an identity guard at height h preserves whether
the atom is (0,0,u), with that payload, in either direction.

For each fixed h≤s,t through d+1, the identity guard of height h
takes Safe_s to Safe_t. For h=0 all calls on the guarded value
block, and the atom test is unchanged. For h+1 the call wraps its
argument at h (use t−1 to s−1), calls the old function, then
transports the result at h (use s−1 to t−1); these are the two
directions of the smaller lemma. In all cases use the successor
closure of Run for the literal administrative steps. In particular
wrap_d takes Safe_{d+1} to Safe_d and also Safe_d to Safe_{d+1}.
This is not an unguarded subtyping rule.

Here are the remaining proofs, still within arithmetic.

1. Build(n,l) is Good to Safe_d whenever the pool entries are
   Safe_d, for any current box. Induct on n with every pool,
   continuation and current box quantified. Pick is a pool entry
   or blocks. Bind returns a wrapped closure: before wrapping it
   satisfies Safe_{d+1} by the induction hypothesis on the smaller
   body with a new Safe_d entry. Its atom is absent. Feed builds
   both smaller expressions in the old pool; the function wrapped
   at d can be used at d+1 for the second result. The two disabled
   cases block.
2. Loop(n,f) is Good to Safe_d on a Safe_d initial value and
   function f, by number induction and the same wrapped call.
   Wrapped num(n,true) is Safe_d: before wrapping, a call on a
   Safe_d f returns wrapped iter(n,f), whose next call runs exactly
   this Loop. The closure-like boxes have no atom. Opening is never
   tested.
3. Run(v,observe::k) follows from Safe_d(v). The only relevant
   observable payloads are endMark, which ends, and gate f, whose
   property supplies exactly the following Ask. All other cases
   block. Wrapped dot is Safe_d: it has the end atom; on a Safe_d
   argument f its bare call returns a wrapped tag with payload
   gate f. Calls on the bare tag block. For the gate test, each
   digit n gives wrapped num(n,true), passed to wrapped f and
   then Observe, already covered. No circular Run assumption is
   being made: the gate property is built from f's safe call.
4. Launch builds with the singleton safe pool and then observes.
   Thus the empty cone is good. If the original D has an invalid
   member, take its numerically least invalid member instead. This
   gives a least D-member for the full order whenever D is inhabited.

These are ordinary finite proofs for each standard d; the only
unbounded inductions above use ordinary arithmetical formulas
relative to D (including lexical codes, arbitrary n and finite
histories). No collection of all the formulas Safe_h is assumed.
In the external standard model the argument applies to any actual
subset D. Hence K_d is well-ordered, and the physical tree is
well-founded. Its rank is at most the order type of K_d, by using
each history as a strictly decreasing label along extensions.

## 4. From an arithmetic proof to a decreasing notation on real answers

Work externally on the single proof of ∃i B(i) from §1. For clarity
we spell out the infinitary proof transformation used for the estimate.
Ordinal annotations below ε₀ use finite ordinary Cantor normal forms,
with computable comparison, sums, products and α↦ω^α. No rank of an
unknown order is needed to choose an annotation.

### Finite and infinitary rules

Take a one-sided classical sequent system, sequents read as disjunctions,
formulas in negation normal form. Use the usual ∨ (both disjuncts in
one premise), ∧ (one premise per conjunct), ∃ (a term witness) and
∀ (fresh variable) rules, cuts, and number induction with base and
successor premises. Exchange, contraction and weakening may be explicit.
Use literal identity and the elementary arithmetic axiom schemes,
the two graph axioms and the definition of B. This is an ordinary
presentation of the first-order theory: identities at compound
formulas are derived by induction on formulas; the induction axiom is
obtained by the induction rule under the negations of its premises;
conversely the rule follows from that axiom. Arithmetic axioms can be
taken as the universal closures of defining and equality laws, plus
the ordinary elementary predecessor axiom. Congruence for arbitrary
formulas follows by logical induction from atomic congruence.
Classical finite derivations in these rules are the compiler's input.
Induction can conclude ∀i A(i) from Γ,A(0) and Γ,¬A(i),A(Si)
with i fresh for Γ. Other common syntactic presentations first need
their finite translation to these rules.

Assign numbers to free variables. Interpret every ground arithmetic
term by its numerical value. For formulas with bound variables, use
the corresponding numeral instances as the children of the
quantifier. These families can be represented by their finite
templates and current substitution environments, using named
occurrences and explicit exchange/duplication maps. Terms are
oracle-free. Thus a designated instance using a closed arithmetic
term and the one using its computed numeral agree at every further
grounding. This identification can be carried by the substitution
map; no test of equality between infinitary functions is required.

Index the resulting sequents also by a finite list p of successive
values of the arbitrary F, starting at address 0.

* A leaf must exhibit **one computed true literal** in its sequent.
  Pure arithmetic literals are decided directly. Either sign of
  F(i,x) is decided only after i<length(p); either sign of B(i)
  requires i+1<length(p). A known truth is permanent under extension.
* Read has one child for each n with p extended by n, same sequent.
  All other rules preserve p. A silent unary copy may be used.
* ∀ now uses all numeral children; ∃ specifies a numeral. The
  ordinary propositional rules are unchanged. Every introduction
  may retain its principal formula in the premises; we can always
  take it to do so by weakening. Cut has the usual two premises
  Γ,C and Γ,¬C above Γ. Only the arithmetic proof, not the assigned
  order E, is subject to cut elimination.

The infinitary derivation carries an ordinal tag H at each node,
strictly above every immediate child tag. Leaf tags may be zero.
There is a raw translation with tags **uniformly below ω²**,
independent of the assignment and p. Here are the details.

* Literal identity, grounded equality and the computed arithmetic
  laws are proved by propositional rules, reading enough digits for
  the finitely many involved graph literals when required. A bounded
  number of address requests at any fixed grounding costs only
  finitely many successive Reads. Graph totality at i reads
  through i and supplies p[i] as witness; functionality and the B
  clauses at i read through i+1 if necessary. True propositional
  combinations at the resulting grounding have direct proofs by
  their truth tables, expanding logical rules to true literal
  leaves. Universal closures add finitely many ω-rule roots.
  The predecessor witness is elementary. Unbounded finite numbers
  of Reads at different groundings are bounded by a tag ω,
  with any fixed logical overhead placed above it.
* All ordinary inference roots can use the maximum of uniform
  premise bounds plus one. This includes the ω-rule with the
  assignment of its fresh variable varied across the children.
  Structural changes pass to the named occurrences, or use a copy.
* At induction let H bound both premise translations, independently
  of i. To prove A(n), cut the base successively against the n
  successor premises. The label H+n suffices: a cut is above
  the maximum of its children, not their sum at this step. Tag the
  universal root H+ω. With a finite input proof, only finitely
  many additions of ω are needed.

Cut depth is logical depth (literal 0, unary one plus depth, binary
one plus maximum child depth). In the raw translation count all
cuts, including the cuts on induction formulas just introduced.
Let c=0 if none, and otherwise one plus the largest cut depth.
Both the bound and c can be computed by a finite structural scan
of the translated proof schemes.

### Reduction with an actual prefix

Weakening, specialization from p to a longer p′, and inversion at a
designated ∀ or ∧ occurrence all preserve upper tags and the cut bound.
For specialization follow already fixed Read choices, rebuilding
the other rules. For inversion replace the occurrence by the chosen
constituent (or chosen numeral instance) in every side context.
When it is principal, take the indicated premise, inverting the
retained copy recursively and contracting duplicates. When a rule
has other occurrences of the same formula, designations are passed
only to the intended copies. If a literal has its opposite computed
true at p, a designated copy can be deleted everywhere: it cannot
be a truth witness at any extension. This deletion is not available
at an unresolved address. These transformations follow by induction
on tags; weakening also allows already-present copies to be kept
when required by a rule.

Suppose the two cleaned premises D:Γ,C and V:Γ,¬C have tags α,β
and contain only cuts below the depth j of C. Orient C as a
literal, ∧ or ∀, exchanging the premises if needed. There is a
derivation of Γ with cuts below j and tag at most

    α + 2·β.                     (2 multiplies on the left)

Induct on the right proof. If its leaf exhibits truth already in
Γ, use that leaf. Otherwise ¬C is a computed true literal and
we can delete C from D as above. A nonprincipal rule is rebuilt
after reducing against each premise, weakening D to the needed
context and, at Read, **specializing D to the very same reply**.
For β′<β the new child tag is ≤α+2·β′ < α+2·β. The same argument
applies to an already lower-depth cut in V.

If ¬C is a principal ∃, reduce first against its premise with
the retained principal and its chosen instance in context. This
leaves the negated instance. Cut it off against the matching
inversion of D, a smaller-depth cut. For a principal ∨ similarly
reduce with both disjuncts in context and cut them off one at a
time, weakening the inverted premises as needed. The new first
tag can be α+2·β′+1 and the second α+2·β′+2 ≤ α+2·β. This is why
the estimate allows two steps even with retained principals.

Sweep depth j by first cleaning the children and then using this
reduction at cuts of depth j. If the old label is H the new tag
is at most ω^H. At a non-cut root each cleaned child has tag at
most ω^{H′}<ω^H. At a cut, α,β ≤ ω^u with u the larger old
child tag; even α+2·β < ω^{u+1} ≤ ω^H. A leaf is immediate.
For definiteness the root of the result can always be retagged
ω^H. Thus after c sweeps there is a cut-free derivation with
root tag strictly less than T_{c+2}, since ω²<T₂.

These are effective operations on finite generators of derivations.
Each offered numeral or digit gives an index for the relevant
premise. Rebuilding a nonprincipal rule stores the pending operation
on its children; specialization and inversion skip a designated
rule only by entering a smaller derivation. Principal reduction
recurs on a smaller right tag before adjoining the explicit lower
cuts. Induction on tags proves termination of producing any requested
finite view, not a primitive recursive time bound. There is no
search for a successful proof or for a truth about an unknown
infinite sequence.

### Paying exactly the first failure

Starting at the conclusion, the only formulas now encountered are
copies of ∃i B(i) and its numeral instances. A weakening can only
remove formulas on going to a premise. No arbitrary atomic axiom
or complementary pair has been kept as an unchecked leaf. At a
prefix with no failed adjacent pair, no available literal can be
a closing witness. Therefore after finitely many silent steps a
Read must occur: its absence would give either a false leaf or
an infinite strictly decreasing sequence of labels. Read one
actual number. At the very first failed adjacent pair, stop,
whether or not the old proof would have looked at other addresses.
Otherwise continue at the corresponding premise. This produces
exactly the first-failure tree, with no query past the failure
and no future answer used to decide whether to read.

Label live prefixes by the tag at their next Read; label a
first-failure leaf 0. Each edge strictly drops. For a strict
linear order on all naturals the absence of an infinite branch
implies well-foundedness. At current x of order position ξ the
remaining tree has rank 1+ξ (failed answer x is always available);
at the initial Read the rank is 1+ot(E)=ot(E), since the order
is infinite. Consequently ot(E)<T_{c+2}. This is a proof-specific
upper, not a consequence of already knowing the ordinal of PA.

There is even a direct order map. For x scan 0,…,x in numerical
order, retaining the first, then each new E-minimum, among values
not E-below x. The last retained value is x. The retained word
is a legal strictly descending prefix. If x E y, compare decisions on the
common numerical range 0,…,min(x,y). At the first mismatch
with equal preceding retained words, a y-only choice
is impossible: eligibility for y implies eligibility for x and
the previous minimum is the same. Thus either the word for y
is a strict prefix of the word for x, or the first different
retained digit in the latter is numerically smaller. Here the
x-scan cannot end before a still-identical y-scan: x itself is
retained only for x. This embeds E in the extension-first KB
of actual prefixes by a primitive recursive operation.

## 5. A numerical ladder on the very same machine

Here the syntax is finite and no ordinal is passed to the machine.
Use the arrow calculus Z:o, variables, λ, application, and

    Fan_A(f,x):A    for f:A→A, x:A.

Its call-by-name rule in an actual observing context asks for n
then puts fⁿx in the same context. To avoid changing the evaluation
discipline of the stock machine, translate to suspended values:

    C_o = o→o,                  C_{A→B} = C_A→C_B,
    Z† = λz.done,               x† = x,
    (λx.M)† = λx.M†,           (M N)† = M† N†.

For A=A₁→…→A_l→o write Num_A=(C_A→C_A)→C_A→C_A.
Use two typed views of the same outside dot:
done:o and Q_A:(Num_A→o)→o. The last rule is

    Fan_A(f,x)† =
      λa₁…a_l z. Q_A (λn. (n f† x†) a₁ … a_l z).

Start a closed ground script M by running M† done. Erase λ and
application to Bind and Feed, variables to their true lexical
Pick index, and each outside constant to the oldest dot index.
Supply the finite erased script height at Launch. At positive
allowance use digit 1 for Bind, 2 for Feed and 5i for Pick i;
at zero allowance the expression at hand is a variable and i
suffices. These choices are made from the retained syntax pointer,
not from a guessed future. A closure stores its birth pool; a
Feed uses the same old pool for both operands. Allowance slack
does not change the chosen operation. Nondiscriminating steps
can all use digit zero. The only unrestricted numerical answers
of this guide are the digits at Ask.

Why the guard works: give o depth zero and arrows one plus the
maximum of the component depths. Take d at least the greatest
depth of a type in this construction, including Q_A and the
numeral views. Relate a typed value to its usual unguarded CBV
closure, dot, gate, numeral or partially applied iterator, with
any finite list of identity guards each at least the current
type depth. The type is a **view at this occurrence**, not a
global cast of the outside dot. The initial dot can be read
at each listed type. Through a call on type U→V every encountered
guard has positive height h. The actual argument is wrapped at
h−1≥depth(U), the return stack adds the matching transport at
h−1≥depth(V), and the next operation is the original call.
A raw closure installs the actual argument in its own saved
pool. A numeral applied to f returns iter(n,f); its next call
uses n ordinary calls to the very same f, with successive
values and the stipulated wraps. No Opening is performed.
The bare Q_A call on its argument k produces a gate carrying k;
the outer Observe sees this payload through identity guards.
The following Ask digit n supplies the wrapped numeral, calls
the retained k, and observes the result again. The done view at
observation has endMark. All of these are literal cases of the
fixed transition rules. In the guide, calls on Q_A occur only
in tail position before transports and the outside Observe.

For a more formal evaluation invariant, interpret C_o as
suspended ground calculations, tested by one final dummy,
and C_{A→B} by operations taking a suspended A value to a
suspended B value. Creating a suspension and applying it to
fewer than all its arguments, **including the final dummy in
this count**, uses only finite pure CBV steps. This is proved
by induction under related closing assignments: λ builds a
closure, application uses the arrow contract, and the Fan
clause returns its curried closures until the dummy arrives.
On the dummy, Q_A produces one question. Its chosen child
evaluates f† and x† as values, then the n successive applications
by the same contract, then applies the unchanged a₁,…,a_l,z.
Those are precisely the tests for fⁿx. This proves equality of
numerical trees, not of β counts. Multiple forces of one
suspension ask afresh; no old answer is memoized. The finite
preparation and the one-question step can equivalently be read
as a logical relation with semantic ground the well-founded
numerical trees and arrows interpreted pointwise. No claim about
untyped alternate choices is needed for this simulation; §3
covers them.

### Values with effective residuals

Take A₀=o, A_{i+1}=A_i→A_i and

    Tick x = Fan_o(id,x),
    L_i f x = Fan_{A_i}(f,x),
    M_m = L_m L_{m−1} … L₀ Tick Z        (left associative).

The type of L_i is A_{i+2}. The maximum translated type depth
is at most m+5: C_{A_i} has depth i+1, Num_{A_i} depth i+3,
its receiver i+4 and Q_{A_i} depth i+5. All other intermediate
results are subtypes or the translated source types. Thus
guard m+5 suffices. Type trees can be much larger than their
depth. No balanced type tree need be present in a runtime state.

We record more than the rank of M_m. A ground tree represents
α if it has a residual certificate: zero is terminal; otherwise
it is a question with child certificates of nondecreasing
ranks α_n, sup_n(α_n+1)=α. At each use the child rank and
child certificate are computable from n. At type A₁ a value
represents a positive a if, on any certified ground β, it
returns one for β+a. At A_{i+1}, i≥1, a value represents ρ>0 if,
on every A_i value of positive parameter a, it returns one
of parameter a·ω^ρ. In these statements the maps on certificates
are part of the witness. Only Cantor notations below ε₀ are
required.

A pointwise question among an effectively indexed family of
A_i values of strictly increasing parameters with **given**
supremum λ represents λ for i≥1. For i=1, supply β: the child
parameters β+a_n increase strictly to β+λ, so adjoining a
root gives exactly β+λ. For i>1, supply an input of parameter
b>0 and use the preceding case with b·ω^{a_n} increasing
strictly to b·ω^λ. This argument only forms suprema described
by the displayed formulas; no general supremum routine for
computable ordinals is assumed.

Tick represents 1, using a constant child family. L₀ applied to
an action of parameter a and ground β gives children β+a·n;
the resulting parameter is a·ω, so L₀ represents 1. For i≥1
if f represents ρ and x represents a then fⁿx represents
a·ω^{ρ·n}, with strict increase and given limit a·ω^{ρ·ω}.
Thus L_i f represents ρ·ω and L_i represents 1. All operations
on certificates are finite iteration, elementary ordinal
arithmetic, or closure formation for later arguments. By
successive applications the numerical tree of M_m therefore
has a residual certificate of exact root rank T_{m+1}.

## 6. The compiler interface: what can actually be reused

Given the derivation of §4 with c sweeps choose m=c+1. The
finite script and guard d=m+5=c+6 are fixed **before** any
answers. It follows already that one fixed block has numerical
rank at least T_{c+2}, above the supplied E. The prompt tree of
the whole block dominates the script: at Launch and Build choose
the indicated children; an ignored deterministic step has the
same continuation for any digit. The physical tree in turn
dominates the prompt tree.

For an ordered expansion, maintain at a live source prefix a
cut-free Read with upper tag a and a ladder question with
certified rank b≥a. For the source reply n compute the child
tag a_n<a (zero at failure). Recursively for i=0,…,n assign
e(i) the least digit strictly larger than previously assigned
digits with b_{e(i)}≥a_i. At i=0 there is no lower digit
restriction. The search terminates: for any u<b some child
rank is ≥u, and then every later child works by monotonicity.
This also handles a successor b, where an eventual constant
family is allowed. The calculation inspects the indicated
possible *immediate* branches, not future actual answers.
On receiving n use e(n) for this one Ask and retain the
corresponding certificates for the next prefix.

At first failure one may simply stop the prefix embedding
after this digit. If a physically terminal guide is desired,
the just-entered receiver is exactly the λn in the Fan rule.
Peeling its guards leaves its body Build with the numeral
prepended to the saved pool and only transports followed by
the outer Observe. Instead of the usual body take Pick of
the oldest dot. Every saved pool in this guide still contains
that occurrence. The result through the remaining identity
transports has endMark, and Observe stops without another
Ask. This is a choice made by the external guide after
receiving the failed answer, not a new primitive of the clock.

Up to contraction of the private chains and decoding the
chosen digits, the restricted numerical prefix tree is exactly
the first-failure tree. For comparable source prefixes the node
images are comparable by strict extension. At a first split all
private work up to the next Ask depends only on the common
prefix. The first different digit is e(i) versus e(j); their
order is the original order. This proves preservation and
reflection of KB comparisons as well. Composing with the
record-minimum map of §4 gives a concrete recursive order
embedding into the fixed K_d. The finite proof scan and script
construction can be primitive recursive in ordinary syntax
codes. Totality of the residual computation is a different
statement; we assert **computability**, not a primitive
recursive running bound or a primitive recursive embedding on
the original labels.

In particular this construction does not say that an arbitrary
arithmetical test and the normalization of its proof run inside
the three Build choices. Those computations belong to a guide.
They can be implemented by a finite proof transformer with a
lazy premise generator, a Cantor-notation checker, operations on
the above certificates, and a finite-state-description interpreter
for closure creation, application, lexical occurrence and position.
The private evaluator need never enumerate an infinite supply
of replies. A compiler promising unchanged raw Ask digits,
or a plain closed arrow term computing every PA function without
a guide, would require a different argument.

## 7. Calibration and one separator

By §3 each K_d is an instance of §1 with a finite derivation,
so §4 bounds **every** such entire order by some finite tower.
The rank of a physical node is at most its position in K_d:
each child lies strictly earlier, so induction on that position
suffices. By §5 the numerical ranks of the indicated scripts are
cofinal in the finite towers, below or equal to the prompt and
physical ranks of their respective blocks. This proves all suprema stated at the start, including the one over
the proof convention itself. A finite sum of ordinals below ε₀
is below ε₀, so the increasing sum also has type exactly ε₀.
No automatic identity between an infinite sum and a supremum
is needed.

A concrete separator is the PR comparison on all natural codes
of pairs (d,w), first by d, then by K_d, with **no additional
maximum**. Invalid words have the stated priority within their
own guard. No uniform first-order TI proof for this comparison
exists by §4. In Z₂ there is a direct well-order proof: given
a set of occupied codes, choose the least occupied d and form
its section. To make §3 uniform in this arbitrary d, prove by
number induction on h the existence of one set of pairs coding
the columns Safe₀,…,Safe_h for this fixed d and section. The
successor column uses only arithmetical comprehension with the
section and the previous table as parameters. Induction here
can assert existence of a table, using the full second-order
induction/comprehension available in Z₂. No array of arbitrary
sets of sets or simultaneous choice for all d is used. With a
table through d+1 the guard lemma, now an ordinary induction
relative to this table, and the Build, Loop and observation
arguments apply as before. The resulting least member in the
section is least globally. This gives PA versus Z₂ for this
specific schema and comparator. It is **not** a published stock
infer certificate or an identification of an arbitrary
first-order fragment with the PA proof stock.

The cutoff is significant. Deleting quantifier language while
leaving Seal, Replay, or opening of a stored universal recipe
in the operational grammar would invalidate the finite-column
argument. We have not inferred a first-order floor by equating
'grade zero' with 'no grades'.
