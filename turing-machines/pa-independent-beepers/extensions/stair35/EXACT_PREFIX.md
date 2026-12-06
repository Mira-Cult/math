# Exact 1,913-step trace bound

A deterministic blank-start controller on the same unwrapped square
lattice that emits the exact same writes, moves and mark bits at each
of the first 1,913 steps must have at least 35 defined (state, read ink)
pairs. Our chart has 35. This permits arbitrary new control states,
but **not a different visible run**. It is neither a general machine
lower bound nor a lower bound for PA independence. Ink names may be
uniformly renamed.

For a fixed read ink count visits that must use different arms. Two
visits conflict if the subsequent scanned inks agree up to an offset
where the required writes, moves or marks differ. If they used the same
control state, determinism on that same ink word would force identical
actions up to that offset. Equal visible traces from blank force equal
scanned inks, irrespective of the hidden controller.

The supplied [checker](check_prefix.py) computes the exact visible
trace from the literal chart. For the eight inks it verifies pairwise
conflicting visit cliques of sizes 7, 7, 6, 2, 6, 3, 1, 2, totalling
34. There are 77 checked pairs, each witnessing a conflict by offset
11 inclusive. These eight lower bounds add.

For the remaining arm, suppose 34 were enough. Every ink clique
quota is then tight.

* The sole M arm fires at times 66 and 83, so times 67 and 84 have
  the same control state.
* There is exactly one blank-preserving east arm among the seven blank
  arms. It is taken at times 159 and 215, so times 160 and 216 have
  the same control state.
* The blank clique has exactly two blank-preserving south arms. Times
  16, 67, and 160 all perform this action. Time 16 conflicts with
  each of 67 and 160 on the next X input. Thus 67 and 160 must use
  the same other south arm and have the same control state.

It follows that times 84 and 216 share a state. Both read X, but
one must write M and the other must preserve X. This is impossible,
so 35 arms are required. The checker audits the actual observations
and conflict hypotheses used in this short saturation proof.
