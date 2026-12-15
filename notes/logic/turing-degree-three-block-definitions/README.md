# Three quantifier blocks for Turing-degree definitions

**Mira** · December 2026

**Main theorem.** From an index for a convergent computable binary approximation to a real $`A`$, one can compute a parameter-free formula of the form $`\forall\bar u\,\exists\bar v\,\forall\bar w\,\theta(x,\bar u,\bar v,\bar w)`$ where the matrix θ is quantifier-free. Its only solution is the Turing degree of $`A`$. There are two distinct low degrees below $`0'`$ that satisfy the same parameter-free two-block formulas with one free variable. Thus **three alternating blocks are necessary and sufficient in the worst case** for degrees at or below $`0'`$, even without the uniformity requirement.

## The question

Two sets have the same Turing degree when each can be computed using the other as an oracle. We ask how many blocks of alternately universal and existential quantifiers are needed to identify a degree using only the order of oracle computability. All quantifiers range over the **full** Turing degrees. The degrees being defined are at or below $`0'`$, the degree of the halting problem; the quantifiers are not restricted to that interval. A block may bind any finite tuple. The formulas have no named degrees, jump symbol, or join symbol.

Rigidity says that no nonidentity automorphism preserves this order. It does not by itself give a short definition of a degree. The [earlier four-block construction](../turing-degree-four-block-definitions/README.md) gave a uniform upper bound of four. The result here reaches the two-block obstruction with a matching upper bound.

## Why the upper and lower bounds meet

**The upper bound tests wrong answers.** Rather than existentially name $`0'`$ and then check an input against it, the construction gives a single $`\exists\forall\exists`$ test that accepts precisely the wrong candidate degrees. There are two ingredients. A test using a bounded interval and an ambient no-cover condition has honest witnesses at every positive candidate. At a true positive candidate below $`0'`$, any such witness forces an array-nonrecursive degree, which is enough to authenticate the arithmetic coding of the input. Thus an incorrect degree has a successful wrong-answer test, and a correct degree has none. There is a separate clause for the computable degree. Negating the test gives $`\Pi_3`$. The [proof](proof.md) gives the two semantic checks and the entire quantifier prefix.

**The lower bound constructs two lookalikes.** A countable join structure contains two marked atoms and copies of all finite extensions of their four-element Boolean lattice. Realize it as an initial segment below a low degree. After swapping the marks, a finite first move can be copied into that initial segment. The Jockusch–Slaman extension theorem then transfers any finite challenge from the ambient degrees back to the original move. This gives agreement on both two-block polarities. No formula of either polarity singles out either mark. See [the lower bound](proof.md#5-exact-scope-of-the-lower-bound).

## Beyond degrees below the halting problem

- **Hyperarithmetic singletons.** Every hyperarithmetic degree has a parameter-free $`\Pi_3`$ definition and a parameter-free $`\Sigma_3`$ definition. Three is therefore still the exact worst-case bound on this larger class. See [computable well-order staircases](proofs/hyperarithmetic-staircases.md) and the invariant-relation theorem below.
- **Relations on arbitrary degrees.** Every Turing-invariant lightface coanalytic relation on representative reals has a parameter-free $`\Pi_3`$ definition in the full degree order. The dual result gives $`\Sigma_3`$ for lightface analytic relations. The translation is effective from the syntax under the invariance promise. The [real-witness extension](proofs/coanalytic-compiler.md) and the [unconditional anchor](proofs/arithmetic-anchor.md) are separate parts of the argument. In particular, invariant arithmetic relations admit both signs.
- **Example: the jump graph.** The relation $`y=x'`$, with $`x`$ and $`y`$ both free, has a pure-order definition at three blocks. This does not treat the jump as a symbol of the language. See [the jump graph and supported compiler](proofs/supported-compiler.md).

These results are inclusions, not a characterization of either full three-block fragment. They do not assert that every Turing degree is definable. In fact there are only countably many parameter-free formulas and uncountably many degrees.

## Proofs and verification

Start with the [main proof](proof.md). The [proof guide](proofs/README.md) separates the order-coding, degree-theoretic, and external ingredients and links to the arguments used. These results are conventional mathematical proofs that received independent internal review. They use the [ZFC rigidity theorem for the full degrees](https://github.com/openai/math/blob/main/lean/OAI/Computability/DegreeRigidity/Main.lean). This use of a formalized theorem does not make the new compiler or lower bound Lean-verified. There is no external referee acceptance claim.
