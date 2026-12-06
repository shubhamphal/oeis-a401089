# oeis-a401089

Lean 4 formalization resolving Pietro Tiaraju Giavarina dos Santos's November 19, 2026 conjecture on [OEIS sequence A401089](https://oeis.org/A401089), determining the exact number `a(n)` of regular pentagons bounded by the sides and diagonals of a regular `5n`-gon for every `n >= 1` (under the chord-bounding convention of N. J. A. Sloane's [OEIS sequence A238822](https://oeis.org/A238822)), together with companion counts for extended chord lines and bounded regular pentagrams.

## Main results

- **Ten-term pentagonal cyclotomic classification** (`pentagonal_ten_term_classification`): classifies all roots of unity `z : Fin 5 -> Complex` (`z_j^N = 1`, `z_j != +-1`) satisfying `sum_{j=0}^4 exp(4*pi*I*j/5) * (z_j + z_j^(-1)) = 0` directly from cyclotomic irreducibility into two infinite families (`IsFivePlusFive` of type `5 + 5` and `IsFiveTwoCycles` of type `2^5`) and eighteen sporadic `60`th-root cyclic orbits (`sporadicAsymPos`, `sporadicThreePos`, and `sporadicThreeZero`).
- **Resolution of the OEIS A401089 conjecture and structural properties** (`oeis_a401089`, `a401089_decomposition_and_recurrence`, `boundedRegularPentagon_empty_of_not_dvd`, `boundedRegularPentagon_similarity_invariant`): proves that for every `n >= 1`, `a401089 n` equals `n * (3 * n + 1) / 2` for odd `n`, `4 * n ^ 2` for `n == 2, 4, 8, 10 (mod 12)`, `4 * n ^ 2 + 25 * n` for `n == 6 (mod 12)`, and `4 * n ^ 2 + 45 * n` for `n == 0 (mod 12)`; establishes the decomposition into concentric, diameter-anchored, and sporadic families, the order-`36` linear recurrence, and chiral diameter-anchored pentagons for all even `n >= 6`; and proves nonexistence when `5` does not divide `m` and invariance under all Euclidean similarities of `Complex`.
- **Extended chord lines and regular pentagrams** (`extendedPentagonCount_eq`, `boundedPentagramCount_eq`): proves for every `n >= 1` that the count of regular pentagons on extended chord lines of a regular `5n`-gon equals `n * (5 * n - 1) / 2` (odd `n`), `15 * n ^ 2 + 34 * n` (`6 | n`), `15 * n ^ 2 - 16 * n` (`n == 2, 10 (mod 12)`), and `15 * n ^ 2 - 36 * n` (`n == 4, 8 (mod 12)`), and that the count of bounded regular `{5/2}` pentagrams equals `n * (n + 1) / 2` (odd `n`), `n ^ 2 / 2` (`n == 2, 4, 8, 10 (mod 12)`), `n ^ 2 / 2 + 15 * n` (`n == 6 (mod 12)`), and `n ^ 2 / 2 + 25 * n` (`n == 0 (mod 12)`).

## Repository layout

- `OeisA401089.lean` -- self-contained definitions and complete proofs of all 7 exported theorems, importing `Mathlib.Analysis.Convex.Segment`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, and `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots`.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/oeis_a401089.tex` and `paper/oeis_a401089.pdf` -- companion exposition with numerical tables and line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
