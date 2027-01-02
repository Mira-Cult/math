# Scalar normal envelope and obstruction to untyped finite-receipt closure

## Positive scalar envelope (externally staged)

For any coded dilator D define H_D(X) = sum_{x in X}(1 + D(X|x)).
Here X|x is the strict initial segment below x. A position is either
the marker at x, or an admitted finite-support D-position over X|x.
Order first by x, then put the marker before the local D fibre,
then use the original finite-support comparison. Along an arbitrary
embedding of X, map the distinguished x and local support into the
new cut; support is exactly {x} union the original local support.
The exact range law follows: if all these support points are in the
image, x is in the image and every preimage of a point below x lies
below its preimage x, so the D range law supplies the fibre preimage.
Naturality and composition follow from the cut embeddings and D.
The strict cut at marker y is exactly the positions all of whose
support lies below y: every support includes its distinguished x and
the others lie below x. This holds even for ill-founded linear
inputs. For a well-order X the lexicographic sum of well-ordered
fibres is well-ordered. Thus H_D is a support-normal dilator and
its ordinal function h_D is normal (strict increase and continuity
follow from initial-cut preservation and finite-support range).
This proof is internal to any source with arithmetic comprehension
and the given D preservation proof.

At the top point of X+1, the entire D(X) embeds into H_D(X+1).
In particular h_D(1)=1+otp(D(0)). Apply to the actual finite open
aggregate prefix D_(g,n). The independent equational proof in
equational-upper.md supplies same-grade preservation of each fixed
D_(g,n), hence each fixed H_D. This is an explicitly scalar unary
family: raw names are either (x,0) or (x,1, finite canonical receipt,
increasing support below x); comparison is structural on finite
support and receipt. Transport support and search for its least
receipt, as before. The fixed source cut at input 1 and its successor
are provably WO in Z_(g+2); therefore h_(g,n)(1)<alpha_(g+2).
The already exact lower embedding of every closed pure formation
into the nullary value of an open prefix, followed by the top-block
embedding, gives sup_n h_(g,n)(1)=alpha_(g+2).
Externally over grades the supremum is alpha_omega. No uniform source
WO of the union is asserted. The family uses scalar arguments only
and is support-normal, but its external finite index selection still
comes from the higher-kind formation of D_(g,n); it is not a
first-order scalar generation theorem independent of that formation.

Checked NormalEnvelope.spec, .normal, .initial, .embedFiber,
.embedAtOne, and NormalAggregateEnvelope.normalStageCut,
.normalStageLower (actual gradeNorm lower). The grade-local
equational source proof giving the displayed upper remains the
paper argument.

A second negative control: no total scalar order of operator codes
supports an application monotone in its operator argument and
realizing all pure order-context operators. Take F(X)=X+X and
G(X)=1+X. Their exact values cross already at 0 and 2:
F(0)=0<1=G(0), F(2)=4>3=G(2). Equality of scalar codes contradicts
the first comparison; either strict ordering contradicts monotonicity
at one argument. This needs only weak monotonicity in the operator
coordinate, not monotonicity in the input. It does not exclude
unrelated syntactic indices, or normal scalar functions individually
(these two examples are dilators, not asserted normal).
Kernel checked noMonotoneScalarApplication.

## Negative control: the untyped position receipt alphabet

Keep the exact inert constructors, beta equations and finite position
receipts of the equational order, but drop the typed/candidate
formation restriction. This does not preserve well-foundedness.
Let F be the finite raw expression
  lambda x. (indexedSum (lambda n. x x)) + 1
and E = F F. A single literal beta edge gives
  E ~ (indexedSum (lambda n. E)) + 1.
This is an exact finite raw expression, not a recursively defined
Lean constant. Let p_0=right(unit) and
  p_(k+1)=left(index(0,p_k)).
The beta equation admits p_0, and at index zero one beta edge returns
E, so each p_(k+1) is admitted using the finite receipt for p_k.
The left summand is below the right root, so p_1<p_0; lifting this
comparison by left/index0 gives p_(k+1)<p_k for all k.

The actual finite checker accepts the recursively constructed receipt
at every k, with arbitrary chosen base-membership and comparison
functions (they are not consulted here). Strict checked
UntypedReceiptObstruction.loopEquationEnds, .loopReceiptReads,
.loopPosBefore, .loopNotWF, .loopNotGenerated. This is a counterexample
in the exact comparator, not merely a nonterminating program whose
rank was artificially set. Finite receipt legality alone cannot
substitute for a genuine safe formation domain.

## Sharp strengthening: ground-generation is Π¹₁-complete

Let T be a recursive prefix-closed tree of finite sequences of natural
numbers with the empty node present. Use a fixed primitive-recursive
finite sequence coding with append. There is a uniform effective
compiler of its membership test to a finite raw expression family
E_s satisfying the equations
  E_s ~ indexedSum(f_s)+1,
  f_s nu(n) ~ E_(s⌢n) if s⌢n∈T,
  f_s nu(n) ~ 0 otherwise.
For completeness of the compiler argument, PR number functions are
represented by ordinary Church encodings: zero, successor and projections
are immediate, composition is application, and recursion uses Church
iteration of a pair (current index,current value). Hence append and
any PR tree test have effectively formed raw lambda representations
whose application to actual Church numerals is beta-convertible to
the correct numeral or Boolean. The translation from a well-formed fixed PR AST to a raw lambda
expression is itself PR by course recursion on syntax code (renaming,
substitution and constructor assembly are PR). This is a syntax
compiler, not a universal PR evaluation of a program index. For a
total recursive tree test with index i, use Kleene's primitive
recursive computation-certificate predicate T(i,input,u) and output
function Out(u). Both have the above PR encodings. An untyped
fixed-point expression recursively tests u=0,1,... and returns
Out(u) at the first accepted certificate. Totality of this particular
tree test ensures finite beta conversion on each actual input.
PR tests suffice for the hardness reduction below; no uniform
normalization of the simulator is claimed.

Build the finite raw expression
  Phi = lambda r. lambda s.
      indexedSum (lambda n.
        if T(append(s,n)) then r(append(s,n)) else 0) + 1.
Use Church Boolean conditional lambda b. lambda x. lambda y. b x y.
Let U=lambda x.Phi(x x) and V=U U. A literal beta step yields
V~Phi V. Define E_s=V nu(code(s)). One unfold and ordinary beta
equations give the root equation, with f_s the indicated lambda.
Specializing its argument, compute append and the PR tree test on
Church numerals and select the branch. In the positive branch use
congruence along the finite numeral computation; no recursive
E_(s⌢n) call needs to normalize. Thus all equations have finite
certificates uniformly in actual inputs. This constructs a raw
expression from the tree index without assuming T well-founded.
The expression code compiler is effective (syntactic assembly from
a PR program representation).

There is exact address readback. For a node s∈T use p_s defined
by p_empty=right(unit), p_(n::s)=left(index(n,p_s)).
At the root, each p_s is admitted using the node equations.
Conversely head cancellation implies a position is either the right
unit, or a left/index position at some n. In the latter case the
0 equation forbids an absent child, and finite address induction
extracts a valid descendant path. Thus the root alphabet is exactly
{p_s:s∈T}. Its structural order is the Kleene–Brouwer order of T:
distinct first differing digits are compared naturally, extending
a prefix makes a strictly smaller position. This follows by finite
path induction and does not require T well-founded.

If T is well-founded under immediate child, induction over that
relation proves E_s∈G for every s∈T: all child expressions are in
G by induction, absent children are beta-equal to 0 in G, indexed
closure and addition of 1 yield E_s in G. Conversely if E_empty∈G,
generatedGood gives well-foundedness of its position relation.
The node map strictly decreases for every child, so inverse-image
and subrelation well-foundedness give well-foundedness of T. This
avoids choosing a descending branch. The kernel-checked theorem
EquationalTreeObstruction.treeGeneratedIff is exactly the two
implications for an arbitrary tree equipped with the three displayed
equations. treeAlphabet checks exact address readback. The uniform
PR-tree lambda-expression compiler above is a paper construction,
not checked as a literal compiler function.

Finally G is Π¹₁ as a set of numerical raw expression codes:
membership asserts "for every subset C of codes, if C obeys the
arithmetic closure clauses (including finite beta equation transport
and forall-n indexed closure) then the code lies in C". The clauses
are arithmetic with parameter C because equation existence has a
finite numerical certificate. Conversely well-foundedness of PR
rooted trees is Π¹₁-hard uniformly. To see the reduction, put a
Σ¹₁ predicate into the form exists f forall n R(e,f,n) by moving
the arithmetic number quantifiers to prenex form and Skolemizing
existential witnesses into f (pack the finitely many witness functions
and the original set into one total numerical function). R is a
recursive oracle predicate total on every full oracle and input.
Form the PR prefix tree of finite oracle segments sigma for which
no simulation of R(e,sigma,n), n<length(sigma), for at most
length(sigma) steps, has halted false using only defined oracle
entries. Rejecting a segment is permanent under extension. The
empty segment is present; a satisfying full oracle gives a branch;
any infinite branch satisfies all R(e,f,n), since each false computation
halts after finitely many steps and finitely many oracle queries.
This is one fixed PR bounded-oracle-simulation tree predicate
T(e,s) for the fixed Σ¹₁ normal-form oracle machine. Its tree at e
has an infinite branch iff the Σ¹₁ predicate holds. The absence
of an infinite branch is equivalent to ordinary child-relation WF
on its prefix-closed reachable nodes: otherwise a nonaccessible
node exists, root nonaccessibility follows along its finite prefix,
and repeatedly choosing the least nonaccessible child (which must
exist by the Acc constructor) produces a branch in the classical
metatheory. In the compiler for the complement problem keep the
fixed PR syntax for T(e,s) and insert the Church numeral for e.
The map e to the resulting closed E_empty code is PR, not evaluation
of arbitrary PR indices. Therefore G is Π¹₁-hard as a subset of
closed raw expression codes, hence Π¹₁-complete.

Consequences: no recursive or recursively enumerable exact global
type-free admission test for G can exist. Even weaker, finite receipt
admissibility without safe root domain admits ill-founded orders.
A prospective scalar notation must impose some genuinely restrictive
nonuniform formation or closure condition. This does not prove no
effective narrower first-order scalar hierarchy can be cofinal.
Canonical receipts check positions under an already safe fixed root.
Nor does the result imply the fixed-grade type checker must recognize
G exactly; its role is admitting a sufficiently cofinal proper subset.
The result is a structural negative control, not a classical-ordinal
analysis no-go theorem.
