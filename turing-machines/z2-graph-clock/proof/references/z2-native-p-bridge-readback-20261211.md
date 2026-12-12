# Typed choice to BM4, III: preservation, readback and the weak-base argument

11 December 2026. Mathematical proof; not Lean-checked. This completes the argument in z2-native-p-bridge-geometry and z2-native-p-bridge-compiler (both dated 20261211). I use weak-head, **not** strong or call-by-value, reduction as specified in part II.

**Claim.** Uniformly from a finite typing derivation of a closed term M:o of System F with products, unit and arbitrary iteration ★ as in part II one computes H,d and a simulation from the one-edge seed S_{H+2} after reply d. Every nonterminal simulated transition consumes a nonempty finite block of actual BM4 moves. Its readback is either unchanged or makes the actual next weak-head step, with any prescribed natural at a choice. In particular RCA₀ proves that well-foundedness of the BM4 seed family implies absence of infinite weak-head plays of all these terms. In the well-founded case the raw weak-head play tree of a term has rank at most the rank of the board S_{H+2}[d].

## 1. Finite syntactic configurations

A proper configuration has the table, rights and marks from part I. Each table entry is one of the constructors of part II. Check its signature and fields at its site against the **nominal** dynamic syntax. Fields are exactly a finite template, references with the specified interfaces, and inert parameters (including free nominal names in types). All such addresses are earlier than the site, except the identity of a marker itself. The template is checked at the source occurrence or type subexpression written in the original derivation. Ordinary captures have the indicated ancestry rights; opaque parameters alone have no such requirement. The active command is checked similarly at the last site; its final answer type is o. Separate command constructors for Eval, Convert, Call, Batch, Open and Stop may be used; unfolding a template into its first operation is a finite dispatch, not a reduction sequence of its own. An implementation may perform that dispatch and the operation as one transition.

Initial boot meets the invariant by the chain construction of part I. Given the invariant, Call reproduces the stored fields and appends its actuals at a new site situated after **all** old records. Inert actuals are thus earlier even if they did not precede the callee's own record. The signatures of part II have strictly lower actual-reference rows, and the call lemma restores all captured rights and marks. Batch can allocate every listed record and the successor by the grade calculation of part II, because the list is in dependency order. This includes each Iter's references g,uᵢ₋₁ for arbitrarily many Iter records. A marker's descriptor is already available, so each fresh brand describes only earlier names. In Open, nominal V(m) can only be a token created for this very m: no wrapper, term value or other token constructor has this nominal type. Its payload type is exactly the descriptor in the marker. The simultaneous typed renaming of part I preserves all references and grade witnesses, including hidden later names in the copied closure, while the public descriptor D₀ of the payload is fixed. Hence the issuer and receiver agree on V(D₀) after opening.

For clarity, the only nontrivial checks on types of commands are:
- term application expects T(A),K(B) at V(A→B); pair selection expects K(Aᵢ); specialization creates K(B[m/X]) for the **brand**, not K(B[D₀/X]) for the actual. Poly at input name m may substitute it in the body environment without material marker rights;
- ConvK takes V(Bᴵ) to K(Bᴼ); ConvT forces T(Bᴵ) with just such a receiver. For arrows the argument conversion exchanges I,O; results keep them; pair selection retains only the selected side. For universals the same fresh formal binder and the same actual nominal parameter are used on each side. Atomic variable cases use the authored placeholder, not dynamic equality of names;
- a method producing V(m) from V(D₀), or conversely, is possible only at the designated placeholder and with the actual saved key. The outward interface of the result of Open contains no occurrences of the new key identity.
Together with the displayed signatures these checks give preservation by finite case analysis on the selected template. No logical-relations or global normalization hypothesis is being used. For progress: Eval always matches a source constructor, Convert a type constructor, Call always has the indicated method (the inert U and Token are never called), Batch and Open are total by the graph lemmas. Done receives V(o), which by nominal typing must be U. Stop is the only terminal.

## 2. Erasure to the raw source calculus

Expand a free nominal name m to the recursively expanded descriptor stored at m. This operation |A| on types is well defined by earlier positions, using capture-free binders. It is used only in this proof. In particular |m|=|D₀| and |Bˢ|=|Bᵃ|. Different names may erase to identical types without being interchangeable keys.

Read records left to right. For a closing environment ρ let M[ρ] denote simultaneous capture-free insertion of the readbacks of its free-variable thunks and substitution of expanded free type parameters. All inserted terms are closed. A thunk or value reads as a closed source term at the expanded interface type; a receiver k:K(A) reads as a weak-head context Eₖ with a hole of type |A| and result o. Define:
    |T[M,ρ]| = M[ρ]                     |Iter(g,u)| = |g| |u|
    |Lam(x,M,ρ)| = (λx.M)[ρ]            |Pair(M,N,ρ)| = ⟨M,N⟩[ρ]
    |Poly(X,M,ρ)| = (ΛX.M)[ρ]           |U| = nil
    |Token(m,v)| = |v|                  |ConvT(…,u)| = |u|
    |WrapArrow(…,v)| = |WrapPair(…,v)| = |WrapPoly(…,v)| = |v|
    E_Done = []                         E_Arg(u,k) = Eₖ[[] |u|]
    E_Sel(i,k) = Eₖ[πᵢ []]              E_Spec(B,X,D,ρ,k) = Eₖ[[][|Dρ|]]
    E_ConvK(…,k) = Eₖ.
Here E[F] is composition putting the inner context F in E. Induction along the finite table proves well-typedness; the only apparent type changes erase by |Bˢ|=|Bᵃ|. Simultaneous expansion and substitution commute with extending an environment at a fresh variable by a closed thunk or brand. In Open the left-to-right address map λ of part I, identity below m, preserves all these readbacks. Prove this by induction on the old address: marker descriptors expand identically by the earlier induction hypotheses; every already read field keeps its erasure and each template is unchanged. In particular the new payload |v′| equals the old token's readback even if its internal method environment used names at or after m.

The state readback is:
    Boot(M)                      M
    E(M,ρ,k)                     Eₖ[M[ρ]]
    Call u(k), u:T(A)            Eₖ[|u|]
    Call k(v)                    Eₖ[|v|]
    Call v(u,k), v:V(A→B)        Eₖ[|v| |u|]
    Call v(i;k), v:V(A₁×A₂)      Eₖ[πᵢ |v|]
    Call v(m;k), v:V(∀X.B)       Eₖ[|v|[|m|]]
    Convert(…,v,k), Open(m,v,k)  Eₖ[|v|]
    Stop                         nil.
A primitive batch command obtained by dispatch can equivalently be read by formally extending the finite table with its displayed expressions and reading the successor. For ★ dispatch keep the pre-choice Eval state until taking that batch.

## 3. Operational check

Every command operation reads either as identity or as **one** raw step. The list of genuine steps is exhaustive:
1. Calling Lam gives term β by the closing substitution identity.
2. Calling Pair gives the indicated projection.
3. Calling Poly gives type β since |m| equals the expanded specialization operand.
4. E(★(a,f),ρ,k) with actual reply n produces Eₖ[(f[ρ])ⁿ(a[ρ])] by induction on the Iter sequence. There is no forcing of f when n=0, and sharing its thunk never memoizes a later choice.
All other actions are silent. Eval decompositions extend exactly the appropriate context; ordinary thunk forcing and Iter dispatch put back the same term; Arg and Sel merely change the notation for a pending call. Spec allocates the brand and wrapper receiver without consuming the type β. ConvK, ConvT and the three value wrappers erase to their underlying arguments, with the same actual argument and receiver at method dispatch. Packing and opening preserve erasure, the latter by the simultaneous snapshot lemma. Boot and Done erase to the initial program and nil respectively. An inline dispatch that would perform two genuine events at once can always be separated at the intervening Call: a Call operation itself consumes the nonempty macro of part I before entering the selected method's next command.

## 4. Weak-base and rank consequences

Fix an infinite raw play recording the actual natural at each ★ step. Recursively construct machine states and a cursor into this play. The state reads as the current raw term. At a silent event leave the cursor; at a genuine event advance by one, supplying the play's chosen natural in case 4. The other genuine events are forced by unique weak-head decomposition. A terminal state is impossible because nil has no successor. This recursion is total with primitive recursive finite steps relative to the play; if a play is presented without move labels, the numeric reply at a ★ transition can equivalently be recovered by bounded search in the target syntax (each additional application strictly increases its tree size). The proof does **not** assume silent computation terminates. Even an infinite silent suffix gives an infinite BM4 play. Concatenate the positive blocks from part I: to see any given output index it is enough to generate that many plus one simulated transitions. These finite-state checks and recursions are formalizable in RCA₀ with ordinary explicit finite syntax and graph codes. In particular they invoke neither a comprehension oracle nor weak König's lemma.

If the actual BM4 tree is well founded, every proper state s projecting t and every immediate raw successor t′ admit a nonempty BM4 path to a proper state projecting t′: follow the just-described deterministic silent dispatch with that one intended reply; if it never reaches a genuine step it would already be an infinite BM4 path. A premature Stop is impossible when t has a successor. By induction on the BM4 node, ht_raw(t) ≤ ht_BM4(board(s)), using the nonempty extension for each child. This is a comparison of external tree ranks, not a numeric upper bound on local or global runtime. The first setup move is separate.

For the opposite implication one may use the independent fixed-level Z₂ proof generator in z2-native-p-dag-gap and the ordered-to-★ path extractor in z2-native-p-pf-{core,rules,endpoint,board,audit}. The relation to feed the latter is strict one-step extension between legal finite BM4 histories for fixed h, with primitive recursive move validation; on an actual infinite play every challenged adjacent pair is valid. Those arguments concern absence of infinite plays or cofinal ranks as explicitly indicated there. The proof above needs **neither** the published global BM4 ordinal identity nor an interpreter for arbitrary proof search. It is a direct reduction from the typed choice machine, not a proof that arbitrary untyped runs or arbitrary open graphs normalize and not an independent termination proof for BM4.