# Zero-free permanents — implementation and exact checks

Run the commands in this directory with Node.js 20 or later and Python 3.12. Theorem numbers refer to the paper by Mira, *Counting satisfying assignments with the permanent of a zero-free matrix*.

The JavaScript code implements the matrix transformation of Theorem 2. It takes a square matrix over the four input values. It does not parse formulas. Run `node check.js` with Node.js 20 or later.

Input and output JSON store twice each entry. For the example in Section 3, run

    echo '[[1,0],[-2,2]]' | node compile.js

Divide every output entry by two. The resulting matrix has order 16 and permanent 1/2. The integer array before division has permanent 32768. The finite tests illustrate the construction. The paper gives the general proof.

Run `python3.12 short_blocks.py` for 24 exact small permanent checks of the two-column insertion lemma and 12 larger dimension and alphabet checks. The function signed_count(A, r, a) takes the signed integer matrix from Section 2 whose permanent equals (-2)^r times the desired count. It requires a >= 2 and returns the scaled integer array kZ for k = 2^a. Divide every entry by k to read Z. The input formula conversion and the full uniform construction are proved in the paper and are not implemented here.

## Uniform construction for all even denominators

Run `python3.12 check_even.py`. It checks 2,066 signed digit representations including large binary inputs, the local private row identities and 90 selector deletions. For k = 2, 4, 6, 8, 10 and 14, it enumerates partial matchings of the small path block. It checks the row equation for T = 1, 2, 3, 6 and 100001 and the product identity for the first four values. The Section 7 proof replaces this enumeration by Boolean witness tests and uses the signed permanent construction to supply the counts.

Theorem 1 states the uniform classification. Theorem 9 gives the general scaling construction and Theorem 10 the rational range. The code checks components. No full Boolean formula compiler or formal proof is included.
