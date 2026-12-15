# Typed choice to BM4, I: the three graph operations

11 December 2026. Mathematical construction; not kernel checked. This is a direct compilation of the operational typed-choice calculus of part II, **not** a reimplementation of a Hilbert derivation. The resource idioms (ordinary call, a chain at a reserved row, and opening a freshly sealed membership token at a copied position) are adapted from Goucher's [IntrinsicQuantified](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/IntrinsicQuantified.lean), [IntrinsicDescriptor](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/IntrinsicDescriptor.lean), [IntrinsicFuelAllocation](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/IntrinsicFuelAllocation.lean) and [IntrinsicStoredTransfers](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/IntrinsicStoredTransfers.lean). Corresponding checked source blob hashes: 9226026d8223659607e2aa60ea4178cbc603f6ac, 4333fdc8da53d00d445db624bf278fb52f710ea9, 1c7f666bb3f370612e55e3968989a7f814d70559, b195735e3c6e6d2b34a70e9df3e3897af3024064. The use here is syntactic, with finite named types standing in for opaque predicates; there is no model, semantic type comparison, or first/next oracle in this compiler.

## 1. Graphs and routing

Use the [numeric routing bridge](../fixed-copy-bm4-alternative/z2-native-p-legacy-reference-replacement.md). In a board write u Fⱼ v for “u is a strict row-j ancestor of v”. This is checked by following parents. Use a fixed row H above every ordinary interface row. All rights are such ancestry facts, not mutable references in the graph rule.

A working state consists of a generated BM4 board with a last vertex x; a partial table of immutable records at distinct positions u<x; and a command running at x. Positions without records are filler. An ordinary record has a fixed interface row j<H. Each direct reference to it from a later record at v or the running command at v=x must satisfy u Fⱼ v. A stored object that will activate code also has a nonnegative *grade* d. At its position v it saves a chain of d marks f₁<…<f_d<v with fᵢ F_H fⱼ for i<j and fᵢ F_H v for every i. The same invariant holds at x for the currently running command. A shorter chain can always be taken by restriction. Inert records need no marks. Marks do not require unused positions. A grade is the supply of future **allocations before the next transfer**, not a bound on the number of calls remaining in the execution.

Use the finite pivot-exposure argument in the same routing bridge. For b Fᵣ x one can expose exactly (r,b) at the highest direct port of the last vertex, by a primitive recursive sequence of pivots. Each pivot is [1] followed by as many [0] moves as needed to retain just the first fresh vertex. The final vertex keeps the same index, all preceding positions and their relations stay unchanged, and for every j<r all old j-ancestors of x remain j-ancestors. This procedure need NOT retain unused high outgoing links of x. The transition is a macro; no executing command is placed at an intermediate pivot.

Now replay [n] from that exposed port. The surviving block C=[b,x) has copy 0; let bᵢ be its first vertex in fresh copy i. We shall repeatedly use:
1. Every old ancestor of b, at any level, is an ancestor of each bᵢ, since all lie strictly before b.
2. If u Fⱼ x originally and j<r, then u Fⱼ bᵢ for every i≥1. For u≥b this is the cross-block formula. For u<b, both u and b were on the j-chain of x, so u Fⱼ b; use 1.
3. For i<ℓ and j<r we have bᵢ Fⱼ bℓ. This follows because b Fⱼ x.
4. The map λ from old positions before x to one fixed fresh copy, leaving positions before b fixed, preserves every strict ancestry fact. This is just same-copy and prefix preservation.

These facts include interfaces of grade zero (no marks), a callee with row zero (no lower arguments), and external arguments preceding b.

## 2. Ordinary call

Call a record at b of interface row r. It may have ordinary actual references of strictly smaller rows, and inert parameters such as a tag or nominal name. Run its stored method with those actuals and its saved captures.

Expose (r,b). Perform [1] and trim by [0] to the first fresh vertex b₁; use this as the new active position. All old records in the prefix before x remain in place. By 1 the saved captures and the complete saved grade chain at b are accessible from b₁, however high their rows. By 2 every ordinary actual argument is accessible. The previous active command has disappeared. This is a positive finite path of BM4 moves.

Crucially, inert parameters confer no access right. A name can appear in types, but inspecting the sealed payload requires a separate ordinary reference with its own checked row.

## 3. Batch allocation

From a command of grade d+1 install N new records in order, each referring only to old accessible records or to earlier records of this batch. The grades of saved methods and of the successor are at most d. N is an arbitrary natural at execution, including 0.

Let a be the last mark f_{d+1} of the command. Expose (H,a), perform [N+1], and trim to the first vertex of the last fresh copy. Use a₁,…,a_N for the new records, a_{N+1} for the successor. Keep all earlier records fixed and leave every other new position unused. By 2 each old ordinary reference is available at all these positions. By 3 every earlier new record is accessible to all later ones at every ordinary row. Each new position retains the d earlier marks at level H by 1, since those marks were H-ancestors of a. This proves the allocation rule, with no estimate on N and no assumption about later replies. Even an empty batch has paid a genuine move.

An initial command of grade d with no stored records starts from S_{H+2}[d]. Its d+1 positions form a complete ancestor chain on each row ≤H. Use the last as active and all preceding positions as its grade chain. If d=0 the single edgeless vertex has the required empty chain. The first [d] is a deterministic setup move from the one-edge seed.

## 4. Private brands, packing and opening

Types of records may contain earlier brand addresses as opaque atoms. A fresh brand is a marker record at position m with descriptor D, a finite type mentioning only strictly earlier brands. In type expressions read the atom m at rank zero irrespective of D. Let V(D) have row a and K(D) have row a+1. The marker itself has row a+2<H. Merely mentioning m in a type is not a reference authorizing an open.

The only constructor of a record V(m) is a token l of row zero made by batch allocation, with actual references to marker m and to some payload u:V(D). In particular
    m F_{a+2} l,       u F_a l.
Its payload and descriptor are immutable. No constructor makes an arbitrary V(m) out of a raw number or name.

Open at a command holding the actual marker m, token l:V(m), and receiver k:K(D). Thus m F_{a+2} x, l F₀ x and k F_{a+1} x. Expose (a+2,m), perform [1], and trim **through the copy l′ of the token position**, not just to m′. Position l′ is the new active command; no token is installed there. Keep all old records in the prefix before x. Into the fresh copy of [m,l) copy every occupied record by λ, simultaneously renaming all physical references, marks, and brand addresses in the snapshot. A brand position earlier than m is unchanged. Every occurrence at or after m refers to a strictly earlier position than its containing record (except the marker's own identity, renamed with its position). Thus all dependencies exist in the copied prefix. By 4 every copied reference and mark remains valid. This renaming preserves the syntax-directed typing of every record by induction in increasing address order. No retired address is reused as an active token descriptor.

The payload u′=λ(u) has its old interface **literally** V(D), since every brand in D precedes m. It is accessible at l′ via u′ F_a l′. Also k F_{a+1} m′ by 2, and m′ F_{a+2} l′ by 4. Nesting and transitivity give k F_{a+1} l′. Thus the new command may be the ordinary call k(u′), of grade zero. No high-level information has been recovered from a rank-zero pointer alone: the disappearing resource was the matching marker edge of rank a+2. A different brand of the same row cannot serve.

## 5. Effectivity and boundary

The current representation invariant supplies every premise of the graph macros. Intermediate filler can be discarded or ignored; the table is not consulted by the BM4 rule. For board width W and full fixed padded height h, pivoting costs fewer than W^h pivots, each of length at most W. The subsequent natural reply and trimming give finite blocks by elementary arithmetic on W and N. All operations and the finite checks on implementations are primitive recursive on explicit codes. The graph carries no program syntax and no proof annotations. The next part verifies one particular full typed-choice machine has exactly these command forms, with bounded H and well-founded code grades.