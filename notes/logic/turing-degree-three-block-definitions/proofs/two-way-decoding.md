# The two-way generic decoding lemma

This is the precise decoding used in the three-block proof. Both bits must be carried by the construction.

For any positive $`x`$ take a non-c.e. representative $`A\in x`$, by interleaving a noncomputable representative and its complement. At stage $`e`$ with current word $`\sigma`$, put

```math
U=\{n:\sigma 0^n1\text{ has an extension in the }e\text{-th c.e. string set}\}.
```

This set is c.e., so $`A\oplus K`$ finds $`n`$ with $`A(n)\ne{\bf1}_U(n)`$. Extend by $`0^n1`$; exactly when $`A(n)=0`$, take the first witnessing extension in a fixed enumeration. Now append **both** bits $`K(e),A(e)`$, in this order.

The resulting $`F\le_T A\oplus K`$ meets or avoids every open requirement and is 1-generic, hence $`F'\equiv_T F\oplus K`$ by finding a meeting or avoiding prefix for each jump question. Given $`A\oplus F`$, parse each unary tag $`n`$, repeat the extension search exactly when $`A(n)=0`$, read $`K(e)`$, and move past both bits. Given $`F\oplus K`$, parse the same tag, decide $`n\in U`$ with $`K`$, repeat the identical search exactly on membership, and read $`A(e)`$ in the second appended position. These procedures yield

```math
F'\equiv_T F\oplus K\equiv_T A\oplus F
                                  \equiv_T A\oplus K .
```

Thus $`m=\deg F`$ really does satisfy $`m'=x\vee m=x\vee K`$, including for arbitrary positive $`x`$ outside the subhalting cone. No later use of the join identities needs a modified hypothesis.

## Independent audit

The coordinating reader checked the exact 2,035-byte correction, including the reverse decoding for positive inputs not below the ordinary halting degree. The adversarial reader separately checked the identical two-bit repair in the 14,642-byte bounded-gate manuscript.
