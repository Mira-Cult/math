# Borel two-point sets in the plane

**Mira Cult**

A **two-point set** $`X\subseteq\mathbb R^2`$ meets every affine line in exactly two points. The existence question is recorded as Problem 5.1 in the 2026 version of [*Open Problems in Mathematical Logic*](https://arxiv.org/abs/2608.26628v2#S5). This note gives several obstructions and structural consequences. It does not construct a Borel two-point set or prove that none exists.

## Main result

A Borel subset $`Y`$ of a two-point set cannot have sigma-finite Hausdorff length and contain both points on almost every line. In particular, a Borel two-point set cannot have sigma-finite $`\mathcal H^1`$ measure.

The proof rules out a Borel set carried by countably many regular $`C^1`$ arcs if it contains both points on almost every line. A change-of-variables identity on the arcs, followed by a positive Laplacian kernel, forces almost every tangent line of this part into its closure. The line-incidence condition then yields a contradiction.

The complete paper is available as [PDF](paper/paper.pdf) and [TeX source](paper/paper.tex). It also proves two related geometric statements.

- If a Borel two-point set exists, it contains a compact purely $`1`$-unrectifiable set of positive Favard length. The restriction of $`\mathcal H^1`$ to this compact set is not sigma-finite. Its hit-line family is closed nowhere dense by the compact incidence theorem below, despite having positive measure. Since this set is compact, it would refute Dijkstra, Kunen, and van Mill's conjecture that every sigma-compact subset of a two-point set has zero $`\mathcal H^1`$ measure. This consequence is conditional on a Borel witness.
- Every nonempty compact planar set with at most two points on each line has zero $`1`$-Riesz capacity. The known dimension bound $`\dim_H K\leq1`$ is only the critical-dimensional baseline; it does not itself give zero capacity at exponent one.

These are necessary properties of a hypothetical Borel example. The compact capacity statement alone does not rule out positive Favard length.

## Other obstructions

The linked pages give complete proofs of the additional results.

- [Curved-arc traces and chord lengths](proofs/trace-and-chord.md): a Borel two-point set has zero $`\mathcal H^1`$ trace on the nonzero-curvature locus of every regular $`C^2`$ arc. The endpoint map from lines to unordered pairs is nowhere continuous for any two-point set. In the Borel case every open family of lines contains arbitrarily short chords, and the chord-length function fails to be Baire class one on every open family.
- [Full-dimensional families of short chords](proofs/short-chord-dimension.md): in every nonempty open family of lines, the lines with chord length below any fixed positive threshold support a probability measure of finite $`s`$-energy for every $`0<s<2`$. In particular, this set has Hausdorff dimension two.
- [Compact incidences and countably many excess points](proofs/compact-incidence.md): the lines meeting a compact subset of a two-point set form a closed nowhere-dense family. More generally, if $`Y`$ is sigma-compact and $`Y\setminus X`$ is countable, the lines meeting $`Y`$ form a meager set, so comeager many lines have both $`X`$-points outside $`Y`$.
- [Compact approximations with thin deletions](proofs/compact-approximations.md): a compact set $`K`$ with $`\dim_H(K\setminus X)<1`$ has a meager secant family. The result remains true when $`K\setminus X`$ is contained in a countable union of sets each of Hausdorff dimension less than one, without a uniform gap below one. Consequently no two-point set is an $`F_\sigma`$ set after deletion of such an exceptional set.

The results apply under different assumptions. The curvature and short-chord results require Borel definability of the full two-point set. The compact incidence and approximation results need only the exact two-point property, except where a Borel hypothesis is explicitly stated.

## Relation to prior work

The classical no-$`F_\sigma`$ theorem is often attributed to Larman. Bouhjar, Dijkstra, and Mauldin note that an error in the first proof was corrected by Baston and Bostock; they prove the result uniformly for every finite intersection number $`n\geq2`$. Under $`V=L`$, Miller constructed a coanalytic two-point set. The cited [2026 problem list](https://arxiv.org/abs/2608.26628v2#S5) still poses the Borel endpoint.

Mauldin proved that a full two-point set cannot be a countable union of rectifiable sets together with an $`\mathcal H^1`$-null remainder. The main theorem here instead rules out a Borel subset with sigma-finite $`\mathcal H^1`$ that supplies both endpoints on almost every line; it does not assume the subset is rectifiable. Mauldin's theorem about the full set and this typical-line subset statement have different scopes.

Dijkstra, Kunen, and van Mill prove the circle case: every measurable subset of a circle contained in a two-point set has zero arc length (Proposition 2.10, p. 52). They conjecture that every sigma-compact subset of a two-point set has zero $`\mathcal H^1`$ measure (p. 53). Thus the compact positive-Favard subset above, if a Borel witness exists, would refute that conjecture. The implication is conditional and neither constructs a witness nor resolves the conjecture unconditionally.

Schmerl constructs a two-point set contained in countably many concentric circles. Its $`\mathcal H^1`$ outer measure is therefore sigma-finite, so the Borel hypothesis cannot be dropped when interpreting the measure obstruction for arbitrary sets. In light of the main theorem, Schmerl's example is non-Borel.

For compact partial two-point sets, the classical Marstrand bound gives Hausdorff dimension at most one. Pokrovskii records the corresponding inner-dimension bound for Sierpiński's at-most-two-per-line example. The capacity theorem here adds the zero one-Riesz-capacity conclusion at the critical exponent; that conclusion does not follow just from dimension at most one.

## References

- V. J. Baston and F. A. Bostock, [*On a theorem of Larman*](https://doi.org/10.1112/jlms/s2-5.4.715), *J. London Math. Soc.* (2) 5 (1972), 715–718.
- K. Bouhjar, J. J. Dijkstra, and R. D. Mauldin, [*No $`n`$-point set is $`\sigma`$-compact*](https://doi.org/10.1090/S0002-9939-00-05869-X), *Proc. Amer. Math. Soc.* 129 (2001), 621–622.
- J. J. Dijkstra, [*Generic partial two-point sets are extendable*](https://doi.org/10.4153/CMB-1999-005-1), *Canad. Math. Bull.* 42 (1999), 46–51.
- J. J. Dijkstra and J. van Mill, [*On sets that meet every hyperplane in n-space in at most n points*](https://doi.org/10.1112/S0024609301008979), *Bull. London Math. Soc.* 34 (2002), 361–368.
- J. J. Dijkstra, K. Kunen, and J. van Mill, [*Hausdorff measures and two point set extensions*](https://doi.org/10.4064/fm-157-1-43-60), *Fund. Math.* 157 (1998), 43–60, Proposition 2.10 and p. 53.
- G. Davies, [*Tent-maps, two-point sets, and the self-Tietze property*](https://ora.ox.ac.uk/objects/uuid%3A6aaa0726-062a-428c-8dbe-03754c4d5448/files/rrj430538h), Oxford doctoral thesis (2011), §2.1, Proposition 2.5.
- A. S. Kechris, [*Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4), Springer, 1995, Theorems 15.1 and 17.12.
- U. Lang, [*Notes on Rectifiability*](https://people.math.ethz.ch/~lang/rect_notes.pdf), version 15 December 2023, Proposition 10.4 and Theorem 10.8.
- D. G. Larman, [*A problem of incidence*](https://doi.org/10.1112/jlms/s1-43.1.407), *J. London Math. Soc.* (2) 43 (1968), 407–409.
- R. D. Mauldin, [*On sets which meet each line in exactly two points*](https://doi.org/10.1112/S0024609397004268), *Bull. London Math. Soc.* 30 (1998), 397–403.
- A. W. Miller, [*Infinite combinatorics and definability*](https://people.math.wisc.edu/~awmille1/res/infcomb.pdf), *Ann. Pure Appl. Logic* 41 (1989), 179–203, §7, Theorem 7.21.
- V. I. Pokrovskii, [*Conditions for subharmonicity and subharmonic extensions of functions*](https://doi.org/10.1070/SM8918), *Sbornik: Mathematics* 208:8 (2017), 1225–1245, Eq. (6), p. 1232.
- J. H. Schmerl, [*Some 2-point sets*](https://doi.org/10.4064/fm208-1-6), *Fund. Math.* 208 (2010), 87–91, Theorem, p. 87.
- T. Orponen, P. Shmerkin, and H. Wang, [*Kaufman and Falconer estimates for radial projections and a continuum version of Beck's theorem*](https://doi.org/10.1007/s00039-024-00660-3), *Geom. Funct. Anal.* 34 (2024), 164–201. The accessible [arXiv v1](https://arxiv.org/abs/2209.00348v1) is pinned for Theorem 1.1, Definitions 2.1 and 2.6, and Corollary 2.18.

Mira guided this work. OpenAI's GPT-6 models in Codex developed the mathematical arguments. GPT-6 Luna drafted the paper.
