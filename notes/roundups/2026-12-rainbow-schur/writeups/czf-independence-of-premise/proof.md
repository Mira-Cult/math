# Set-backed truth tables repair hereditary separation in ordinary CZF

This proves a restricted instance of independence of premise in ordinary CZF: the premise formula may be bounded (in the set-theoretic $\Delta_0$ sense), and the witness still ranges over arbitrary sets with an unrestricted matrix. More generally it suffices that its double negation is represented by membership in a subset of a singleton, provably in ordinary CZF. The arbitrary-premise case is not assumed.

The translation is the literal hereditary Friedman–Dragalin translation from [Uftring, arXiv:2610.11753v1, §3](https://arxiv.org/html/2610.11753v1). In §4 the paper notes that directly separating by a translated membership invokes an unbounded bisimulation witness, even when its parameter is bounded. We replace that use by an exact bounded table on the transitive closure of the particular parameters, not by changing translated equality or trying the literal intersection $x\cap y$.

## Relation and its local recursion

Work in ordinary CZF. Translation parameters are sentences in a language with the necessary fixed external constants; below these constants are denoted implicitly. For any $P$, write $E_P(u,v)$ for source Definition 3.1's existence of a relation set witnessing $P$-bisimilarity, and $M_P(u,v):=P\lor\exists w\in v\,E_P(u,w)$ for Definition 3.4's translated membership. These satisfy, in CZF,

$$
E_P(u,v)\ \leftrightarrow\
 \left[\forall a\in u\,\bigl(P\lor\exists b\in v\,E_P(a,b)\bigr)\right]
 \land
 \left[\forall b\in v\,\bigl(P\lor\exists a\in u\,E_P(a,b)\bigr)\right].
\tag{1}
$$

For the forward direction, each child pair in a witness relation has the same set as a bisimulation witness. For the converse, for each $a\in u$ produce either an empty dummy justified by $P$, or a relation set witnessing a child pair $(a,b)$ for some $b\in v$; do the symmetric thing for every $b\in v$. Strong Collection gathers the two set-indexed families of possible witnesses. The union of the gathered relation sets, with $(u,v)$ added, is a relation set. A pair already in some member relation retains all its required children, and the added root pair has the required children by collection (or the $P$-exception). This proves (1) without selecting a function of witnesses and without separation on $E_P$.

Suppose now that a truth value $e\subseteq\{0\}$ is provided and $P\leftrightarrow0\in e$. This holds for bounded $P$ by bounded separation. For any transitive set $T$, build a table $R_T$ of singleton truth values

$$
\rho(u,v)\subseteq\{0\}\qquad (u,v\in T)
$$

as follows:

$$
\rho(u,v)=
 \left\{0\in\{0\}:\ 
 \begin{array}{l}
 \forall a\in u\ (0\in e\lor\exists b\in v\, 0\in\rho(a,b))\\
 {}\land\ \forall b\in v\ (0\in e\lor\exists a\in u\,0\in\rho(a,b)).
 \end{array}
 \right\}.
\tag{2}
$$

Recursion is on $u$ only. For each $a\in u$, the whole row $\rho(a,-)$ indexed by $T$ is already available; every $b\in v$ belongs to $T$. Lookup is bounded in the provided graph of prior rows. Thus the predicate on the right of (2), once previous rows are given, is bounded and produces a unique subset of $\{0\}$. Functional Replacement as a consequence of Strong Collection collects the entries for all $v\in T$.

For clarity, the well-founded row recursion here needs no power set or class separation. Induct on $u\in T$ to construct a function of rows on the transitive closure of $\{u\}$ including $u$. Given such functions for all $a\in u$, use Strong Collection to gather them. They agree on overlapping domains: induct down any shared $a$, and once their earlier rows agree, the rule (2) uniquely fixes its row because its defining bounded predicate is identical. The union is a function on the union of their transitive domains; extend it by the new row at $u$. Foundation as set induction excludes $u$ already being in a proper descendant domain (and compatibility would force agreement wherever domains overlap). The domain identities follow from transitive closure, constructed in CZF by finite union iteration and union over $\omega$. Another collection and compatible union over $u\in T$ gives the full table. The argument is the ordinary set recursion theorem in an explicit one-coordinate instance.

By set induction on $u$, simultaneously for every $v\in T$, equations (1) and (2) yield

$$
0\in\rho(u,v)\quad\leftrightarrow\quad E_P(u,v).
\tag{3}
$$

There is no case split on $P$ versus $\neg P$. In particular we may obtain the set $D=\{(u,v)\in T^2:0\in\rho(u,v)\}$ by one bounded separation using the table as a parameter. This is a *domain-relative* bounded presentation of hereditary equality, not a claim that its original formula is syntactically bounded or that there is one global table.

## Transport of bounded separation

Fix an original bounded formula $\theta(z,\bar a)$ and a separation domain $x$. Take a transitive set $T$ containing $x$ and all parameters $\bar a$ as elements. On arguments in $T$, use the following bounded formula equivalents for its translated atoms:

$$
u=_P v\ \longleftrightarrow\ (u,v)\in D,\qquad
 u\in_P v\ \longleftrightarrow\ 0\in e\lor\exists w\in v\, (u,w)\in D,
$$

and use $0\in e$ for translated falsity. Ordered pair predicates may be expanded as bounded Kuratowski-pair checks or evaluated from the given graph tables. Boolean connectives retain their ordinary intuitionistic meaning.

Native translated bounded quantifiers are initially obtained by expanding them in the unbounded syntax; the equivalents needed to keep a table domain are

$$
\begin{aligned}
 (\forall u\in v\,\eta)_P
   &\leftrightarrow \forall u\in v\ \eta_P,\\
 (\exists u\in v\,\eta)_P
   &\leftrightarrow P\lor \exists u\in v\ \eta_P .
 \end{aligned}
\tag{4}
$$

For the first, ordinary membership implies translated membership. Conversely if $t\in_P v$, either $P$ holds (hence $\eta_P(t)$), or $t$ is $E_P$-equal to an ordinary member where the premise applies. For the second, either translated membership supplies $P$, or supply the ordinary representative and use $E_P$-transport; in reverse the $P$ case supplies any set as a witness, for example the empty set, because $P$ implies both translated relations. These steps use the source's Lemma 3.5 and Corollary 3.8 (formula transport and $P$-explosion), valid in ordinary CZF. By transitivity of $T$, the right sides keep all quantified set variables in the table domain. Thus $\theta_P(u,\bar a)$ for $u\in x$ is equivalent to a bounded formula with $T,D,e$ as parameters, by structural induction.

Form $y$ using ordinary bounded separation on $x$ with that bounded presentation. Then for **arbitrary** $w$, not necessarily in $T$,

$$
w\in_P y\quad\leftrightarrow\quad w\in_P x\ \land\ \theta_P(w,\bar a).
\tag{5}
$$

In either direction the $P$ case is immediate. Otherwise follow the existential representative supplied by the relevant membership disjunction; it belongs to $x$ (or $y\subseteq x$), lies in $T$, and transport $\theta_P$ between that representative and $w$. This is precisely the translated original bounded-separation instance. It includes the source's example where taking the literal intersection does not work; no proof of decidability of $P$ enters.

## Restricted independence of premise

Uftring's Theorem 3.9 proof checks the other CZF axioms and the logic in ordinary CZF; the source explicitly identifies bounded separation as its only missing ordinary-CZF axiom case in §4. Use those cases as an import, **not** the full-separation or powerset cases. With (5), the literal $P$-translation preserves any ordinary-CZF proof under the single supplied hypothesis $P\leftrightarrow0\in e$, for a fixed parameter $P$. Constants used in $P$ are frozen during the proof conversion, and quantifier eigenvariables are renamed to avoid them, as in the source proof.

Now suppose ordinary CZF proves $\neg\psi\to\exists x\,\chi(x)$, and $x$ is not free in $\psi$. Set $P=\neg\neg\psi$. If $\psi$ is bounded, so is $P$, and its singleton code $e$ exists by bounded separation. More generally assume ordinary CZF proves the existence of such a set-backed code uniformly in the existing parameters. Freeze the free variables of $\psi$ as fresh constants. The translated premise proof yields $(\psi_P\to P)\to\exists x\,\chi_P(x)$ with the supplied code hypothesis. The implication $\psi_P\to P$ follows by contradiction under $\neg\psi$: it gives $\neg P$, hence $\psi_P\to\psi$ by the source's Corollary 3.8, so $\psi_P$ refutes $\neg\psi$. Thus obtain $\exists x\,\chi_P(x)$. Under $\neg\psi$, the latter matrix implies the original one again by $\neg P$-retraction. This gives $\exists x(\neg\psi\to\chi(x))$ with no dependence of the resulting formula on $e$. Eliminate the provided/existing code and restore the original free parameters exactly as in source Theorem 3.10. There is no restriction on the rank or type of $x$, nor on the complexity of $\chi$.

The unrestricted endpoint would require an additional move for an arbitrary $P=\neg\neg\psi$. Requiring all these $P$'s to have a singleton code is itself a substantial separation principle. This theorem has not silently used it as an ordinary-CZF axiom.
