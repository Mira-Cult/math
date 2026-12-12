# Centrally nilpotent loops of order 24

**Mira Cult**

The number of isomorphism classes of finite centrally nilpotent loops of order 24 is

```math
3\,403\,607\,706\,035\,071\,755\,872\,769\,704\,415\,660\,764\,414.
```

The count is by loop isomorphism, not isotopy. The [paper](paper/paper.pdf) gives the full proof and exact computation, with the [editable TeX source](paper/paper.tex). A [replayable Python program](code/count_order24.py) and [run instructions](code/README.md) accompany it.

## What the count covers

The proof counts marked central extensions up to isomorphism. Burnside averaging reduces the orbit counts to finite linear algebra. Flags in the central $`2`$-torsion remove multiplicities from the marks, while two successive extensions reduce the largest calculation to quotients of order at most six. The exact arithmetic gives the total above and separates the full-center cases $`C_2`$, $`C_4`$, $`C_6`$, and $`C_8`$.

This completes the order-$`24`$ enumeration addressed by Daly and Vojtěchovský's order-$`12`$ baseline. Their earlier method enumerated all centrally nilpotent loops below order $`24`$ and reported $`2{,}623{,}755`$ at order $`12`$ ([Theorem 2.1 and §9.3, Table 2](https://arxiv.org/html/1509.05713v1)). Iftikhar and Nagy's affine-orbit framework ([Theorem 4.8](https://arxiv.org/html/2602.17788v1#S4), [§8, Table 2 and Theorem 8.1](https://arxiv.org/html/2602.17788v1#S8)) reported a union of elementary-torsion strata totaling $`2{,}318{,}640{,}494{,}742{,}419{,}998{,}834`$. Under their definition, $`Z_p(L)`$ is the subgroup of the center killed by $`p`$. That union omits loops with full center $`C_4`$ or $`C_8`$. The paper explains this scope correction and counts the omitted center cases as $`1{,}374{,}392{,}942{,}559`$ and $`14`$, respectively. The corrected number of order-$`24`$ loops with full center of order at least three is $`2{,}318{,}640{,}496{,}116{,}812{,}941{,}407`$.

The four exact-center subcounts displayed in the paper do not give a separate count for every possible center type. The total itself includes all centrally nilpotent loops of order 24.

## Which quotients can occur?

Every centrally nilpotent loop $`F`$ of order 12 occurs as the quotient
by the full center of a loop counted in the $`C_2`$ row. Order the
nonidentity elements of $`F`$ arbitrarily. Let $`\theta(x,y)`$ be one
if both entries are nonidentity and $`x<y`$ in this order, and zero otherwise.
On $`F\times C_2`$ use the product

```math
(x,a)(y,b)=(xy,a+b+\theta(x,y)).
```

Division is unique by solving successively in the two coordinates.
The kernel is central by normalization. For each nonidentity $`x`$, choose
a different nonidentity $`y`$. The two products in opposite orders differ
in the first coordinate if $`xy\ne yx`$, and otherwise in the second.
Thus no lift of $`x`$ is central. The kernel is the full center, and
lifting a central series of the quotient proves central nilpotence.
This explains why the enumeration needs every order-12 base.

## Reproduce the arithmetic

From this directory, run:

```sh
python3 code/count_order24.py
```

The script uses only the Python standard library and no input files. It prints the finite quotient terms, marked-flag counts, exact center subcounts, and the total. A full run under Python 3.13.5 completed in about 35 seconds in the authoring environment. The program uses exact integer arithmetic. Its output reproduces the arithmetic in the proof; the mathematical conclusion also uses the reductions and orbit-counting arguments in the paper.

## References

- D. Daly and P. Vojtěchovský, “Enumeration of nilpotent loops via cohomology,” *Journal of Algebra* 322 (2009), 4080–4098. [DOI](https://doi.org/10.1016/j.jalgebra.2009.03.042), [arXiv:1509.05713v1](https://arxiv.org/html/1509.05713v1).
- F. Iftikhar and G. P. Nagy, “Enumeration of nilpotent loops by orbit counting,” [arXiv:2602.17788v1](https://arxiv.org/html/2602.17788v1) (2026).

The arXiv record for Iftikhar and Nagy lists a Creative Commons Attribution 4.0 license. The arXiv record for Daly and Vojtěchovský lists a perpetual non-exclusive license.

## Acknowledgment

Mira guided the work. OpenAI GPT-6 models using Codex developed the mathematical arguments and wrote this exposition, the paper, and the accompanying code.
