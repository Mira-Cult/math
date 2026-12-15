# Replace three unresolved Native-P reference filenames by explicit numeric lemmas

This is a new self-contained routing bridge from existing pinned numeric
results, not recovered text of the three unavailable 20261211 files.
In Native-P Part I §1 replace “wire convex” and “one edge” references by
the exact Goucher/Hunter step of [X/R ancestor law](z2-bm4-xr-proof.md),
§2, used as follows. Only generated numeric boards are needed. References
and rights are finite code-level assertions about those boards; they are
not native tape metadata. Write (u F_j v) when (u) occurs on the
strict row-(j) parent chain (D_j(v)). Eligible parent chains are nested
in their previous-row chains. Each chain suffix after a point is its own
strict ancestry chain at the same row. The “one-edge” construction is
unnecessary as a second implementation: denote a board by these exact
parent arrays and compute each (F_j) by bounded iteration.

Suppose the last column (x) has highest nonempty direct parent row
(r), with parent (b). Write (G=[0,b)), (B=[b,x)),
(d=x-b), (C_i(v)=v+id) for (v ∈  B), and (b_i=C_i(b)).
Split (D_j(v)=U_j(v)V_j(v)) into its initial (B)-part and final
(G)-part. The full-chain law of X/R proof §2 equation (1) says the
new chain at (C_i(v)) begins with (C_i(U_j(v))), ends with
(V_j(v)), and has between them
(C_{i-1}(U_j(x)) …  C_0(U_j(x))) exactly when (i>0,j<r)
and either (v=b) or (b ∈  D_j(v)). For trimmed high rows use padded zeros.

These are the four routing facts used by Part I:

1. An old (F_j)-ancestor of (b) lies in (G). It belongs to
   (V_j(b)), so it is accessible from every (b_i) at the **same**
   row, even (j ≥  r).
2. For (j<r), any old (F_j)-ancestor (u) of (x) is accessible
   from every fresh (b_i). If (u ∈  B), it appears in the copy-zero
   part of the cross-block bracket, since (b) is the first column of
   the new block. If (u<b), nesting puts (b) in (D_j(x)) and
   the suffix below (b) is (D_j(b)), reducing to item 1.
3. For (k<i) and (j<r), (b_k F_j b_i): nesting places (b)
   in (U_j(x)), so (b_k) occurs in the (k)-th translated part of
   that same bracket.
4. For any fixed (i), leave (G) fixed and send (v ∈  B) to
   (C_i(v)). This map sends every old strict ancestry fact between
   earlier columns to an actual strict ancestry fact, because the
   within-copy and (G)-parts are retained in the full-chain formula.
   It does not assert ancestry reflection: intermediate cross-block
   edges can be new. The statement remains valid after keeping any
   copied prefix because parent edges point only left.

These statements are sufficient for ordinary Call, Batch and Open in
the geometry handoff. They do not add free allocation or new reply choices.
For the compact lower proof use the cap-two batch replacement, not an
uncapped runtime instruction.

**Port exposure replacement for the absent dag-pivot reference.**
Use [exact capped launch and finite port exposure](z2-bm4-capped-bootstrap-and-exposure.md),
§2, as part of the actual mathematical proof. If the desired (b F_s x)
is not already the highest direct parent, take one real [1] at the present
highest port ((r,a)), then the exact number of [0] drops to keep only
its first fresh column at the previous active index. The first-copy
formula gives the old active coordinates below (r) and the old
parent (a)'s coordinates at/above (r). Thus every lower row remains
unchanged, and row (r) loses precisely its first ancestor (a).
If (r>s) the requested ancestor remains at level (s); if (r=s)
but (a ≠  b), it remains in the shorter level-(s) chain. A bounded
mixed-radix rank on the active column strictly decreases, because the
first differing row is (r) and its new value is smaller. All candidate
coordinate values come from the fixed prefix or original active column,
so at most (W^h-1) unsuccessful pivots occur for width (W) and
full fixed padded height (h). No claim (h=H+1): the compiler's reserve
row (H) need not equal or bound the active numerical height. Each pivot
is a nonempty paid native block and preserves the earlier numeric prefix.
This fixes the bound in old geometry §5 without affecting any native count
or lower inequality.
