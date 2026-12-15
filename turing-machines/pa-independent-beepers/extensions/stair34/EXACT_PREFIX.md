# The first 737 visible steps of the 34-arm left-root chart force all 34 arms

This proof applies to any deterministic one-head controller realizing
exactly the same writes, compass moves and mark bits from genuinely
blank on the unwrapped integer square lattice. It does not require the
same state set, source factoring, or the same intended macro-operation.
The scan at each time is fixed by the shared moving-write trace from
blank, up to a uniform ink renaming. This is not a lower bound for
alternative traces, PA independence, or other models.

For any given ink r, two visits reading that ink must use different
(state,read) arms if their subsequent input values agree up to a first
different visible action. With the same state and known input word a
deterministic machine could not produce different actions there. The
detached checker verifies such pairwise conflict for seven cliques of
sizes 7,7,6,2,6,4,1, giving 33 arms. There are 79 true conflicts,
all within one further step after the visit.

If a putative controller uses exactly 33 arms, each ink quota is tight.
The unique M arm at times 159 and 204 forces the states at 160 and 205
to coincide. The unique blank-preserving east arm at 144 and 593
forces the states at 145 and 594 to coincide. Three blank-preserving
south visits 17, 145 and 205 share only two arms. Time 17 conflicts
with each of 145 and 205 on the next scanned X. Thus 145 and 205 use
the same other arm. Transitivity yields the same state at 160 and 594.
Both scan X, but their visible actions differ: the former makes M
and moves S, the latter preserves X and moves S. Contradiction.

Consequently 34 arms are necessary for this exact prefix and the
known chart reaches that bound. Time indices are zero-based.
Reproduce with `sha256sum -c SHA256SUMS && python3 -B check_prefix.py`
from this directory. The checker reads the [literal chart](table.txt)
and [marked transition](marked.tsv). It pins both and checks the
certificate's finite observations; no generated trace file is needed.
