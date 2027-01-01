# Comparator-only hiding at the exact proof-theoretic ceiling

The formal module `OrdinalAnalysisExamples.ArityDilator` constructs
`D_R` using finite nonempty subsets, represented by their maximum and
strictly increasing tail. The tail of length zero has its singleton-size
index first; a positive tail of length n+1 has size index n in R. For
same maximum and same tail length, lexicographic tail comparison is the
same as comparison of the increasing full subset (append the common
maximum). The constructor and its support/range and marker-cut laws are
checked for any strict linear order R on naturals, regardless of its
well-foundedness. `preservesIff` is the exact equivalence of preservation
with WO(R); `fullTrace` is existence and uniqueness of the full-support
trace at each positive finite arity, and `emptyTrace` excludes all nullary
traces. `padded_finiteComparison`, `changeOrder_support`, `changeOrder_map`
and `paddedHidden` prove that every canonical finite trace diagram through
a specified size N can agree with ordinary numerical arity while an
arbitrary order R remains embedded in the ω+1 value. `paddedPreservesIff`
shows the hidden tail still exactly controls preservation.

This control also attains the whole calibrated ceiling using no nullary
trace labels of D_R, even with a growing camouflage cutoff. Here is the
paper-level argument, not a claim of a new object-theory proof in Lean.

Let T be a fixed Π¹₁-sound full finite-order arithmetic theory with its
recursive, T-provably well-ordered fixed listing cuts L_d, whose order
types have supremum α_T. Take the actual decidable numerical presentation
of each cut and order all natural numbers as follows: legal numerical
codes form their exact L_d order; every legal code precedes every illegal
code; illegal codes have their ordinary numerical order. (If the
presentation is not unique, use the actual canonical code presentation.)
This defines a total recursive strict linear order R_d on naturals, with
L_d as its initial legal-code block and an invalid-code tail of type
at most ω. T proves WO(R_d) for each externally fixed d: legal codes
are the given well-order, and an infinite descending sequence in the
numerical tail is impossible; a descending sequence entering the legal
block remains there. No proof of a single uniform T sentence asserting
all WO(R_d) is used.

Now pad R_d by its first d numerical arities in the literal constructor
P_d=d+R_d from `padded`. Put

    B_d = D_{P_d}(ω+1),
    S_n = Σ_{d≤n}(B_d+1).

Each B_d contains R_d by the actual `paddedHidden` embedding. Its entire
well-order preservation is derivable from WO(R_d) by the same elementary
proof as the Lean construction: the finite padding is well-ordered;
subsets are compared by maximum, then size, then fixed-length lists;
finite-length lexicographic products of well-orders are well-orders; and
an ordered sum of uniformly specified well-order fibers over a well-order
is well-founded. This proof is formalizable in T, which has full
second-order comprehension and hence the required induction and
uniformly coded finite lists. In particular T proves WO(B_d) for the
individual fixed d. The finite sum S_n is T-provably well-ordered for
each externally fixed n, so its order type is <α_T (adjoining a singleton
also has a T proof). By the hidden embedding, L_d embeds into B_d and
therefore into S_d. Consequently

    sup_n otp(S_n) = α_T.

The S_n are literal increasing initial prefixes of the recursive ordered
sum of the B_d+1. Thus this is an exact, coherent calibrated family. At
every later stage d≥N, the *operator* D_{P_d} agrees literally with the
numerical-arity baseline on every canonical input of finite size ≤N,
by `padded_finiteComparison`; relabeling, support, arity counts, and all
the other structural data agree as well. Every member of D_{P_d}(X)
uses a nonempty actual input support; the later outer sum S_n does
introduce stage labels and terminal points, and is not claimed to have
no constants. The point is that all the hidden source strength already
entered the comparison of arities within D_{P_d}, not its nullary traces.

If desired one may apply the source-independent relative Veblen operator
Γ to S_n: its normal support-cut law makes all inclusions initial; the
natural marker gives the lower bound; each finite Γ(S_n) is again
T-provably well-ordered by its uniform WOP. This yields exact supremum
α_T in genuine Veblen normal forms, while still hiding the source listing
in the comparison of positive trace arities. It is a deliberately
adversarial example, not an independently calibrated ordinal analysis.
