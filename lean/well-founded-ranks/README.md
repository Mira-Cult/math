# Well-founded ranks

Generic well-founded trees, recursive comparison up to rank, strict comparison with a child, and binary joins. No concrete algebra, ordinal notation, source calculus, or machine is imported.

`import WellFoundedRanks` or `import WellFoundedRanks.Tree`. The historical `Aperture.Tree` namespace remains stable so both the graded clock and generalized Laver library use exactly the same declarations. The earlier clock-local file now imports this implementation instead of declaring a duplicate.

The local package has no Lake dependencies; it imports Lean's standard library. The original Lean source is MIT licensed under the [repository policy](../../LICENSE.md).
