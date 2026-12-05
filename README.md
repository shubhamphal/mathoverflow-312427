# Sum and Spectrum of Projective Dimensions of Simple Modules

Lean 4 and Mathlib formalization resolving MathOverflow question 312427
(*Sum of all projective dimensions of simple modules*, posed by Mare on
October 9, 2018; <https://mathoverflow.net/questions/312427>) over every field.

## Summary

For a finite-dimensional algebra `A` of global dimension `n >= 1` with `t >= 2`
isomorphism classes of simple left modules `S_1, ..., S_t`, let
`phi(A) = sum_i pd_A(S_i)`, and let `r_{n, t}` and `s_{n, t}` denote the maximum
and minimum of `phi(A)` over all such algebras (or over connected split-basic
algebras). Using Mathlib's Fibonacci indexing `F_0 = 0`, `F_1 = 1` (`Nat.fib`),
`Mathoverflow312427.lean` proves:

- **Left-Artinian No-Top-Gap theorem, bounds, and counts**: for every nontrivial
  left Artinian ring `A` of left global dimension `n >= 1` with `t` simple left
  modules, `t >= 2`, all simple projective dimensions lie in `[0, n]` and attain
  both `n` and `n - 1`, and `2 * n - 1 <= phi(A) <= n * t - 1` with rigid
  boundary multisets (`artinian_no_top_gap`, `artinian_simple_pd_sum_bounds`),
  `(n + 1)^t - 2 * n^t + (n - 1)^t` ordered tuples, and `C(n + t - 2, t - 2)`
  multisets (`card_admissible_ordered_tuples`, `card_admissible_multisets`).
- **Complete tuple and sum spectrum (`r_{n, t} = n * t - 1`,
  `s_{n, t} = 2 * n - 1`)**: over every field `k`, a tuple `p : Fin t -> Nat` is
  the simple projective-dimension vector of a finite-dimensional `k`-algebra of
  left global dimension `n` (equivalently, of a connected split-basic
  quadratic-monomial `k`-algebra with `gldim A = gldim A^op = n` and unit Cartan
  determinant) if and only if `p_i <= n` and `{n, n - 1}` is contained in the
  image of `p`, realising every sum in `[2 * n - 1, n * t - 1]`
  (`simple_pd_tuple_spectrum_iff`, `realized_pd_sums_interval_and_extrema`).
- **Opposite duality and simultaneous bi-maximal realisation**: over every field
  `k`, a connected split-basic quadratic-monomial algebra of dimension
  `Nat.fib (n + 3) + 2 * (t - 2)` achieves `(phi(A), phi(A^op)) =
  (n * t - 1, 2 * n - 1)` (`extremal_opposite_duality`), and a bridge algebra of
  dimension `t * (t + 1) / 2` (`n = 1`) or `Nat.fib (n + 3) + 4 * (t - 2)`
  (`n >= 2`) achieves `(n * t - 1, n * t - 1)`
  (`simultaneous_bimaximal_realisation`).
- **Three-regime connected two-sided law and Fibonacci rigidity**: for every
  connected finite-dimensional `k`-algebra `A` (without basicness or splitness)
  with `gldim A = gldim A^op = n >= 1` and `t >= 2` simples,
  `phi(A) + phi(A^op)` has sharp minimum `t` (`n = 1`), `max 6 (t + 3)`
  (`n = 2`), and `4 * n + t - 4` (`n >= 3`), and `(2 * n - 1, 2 * n - 1)` is
  realised iff `t = 2` or `(n, t) = (2, 3)` (`connected_two_sided_sum_ge`,
  `connected_two_sided_boundary_realisation`, `connected_two_sided_sum_extrema`,
  `connected_double_minimum_iff_and_disconnected`); for `t = 2`, every
  quadratic-monomial algebra of global dimension `n` has dimension at least
  `Nat.fib (n + 3)` with unique equality quiver `fibonacciQuiver n`
  (`fibonacci_min_finrank_and_rigidity`).

## Layout

- `Mathoverflow312427.lean`: self-contained definitions and proofs (no `sorry`,
  standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: standalone theorem
  interface and kernel verification configuration for the 31 exported theorems.
- `paper/mathoverflow_312427.tex`, `paper/mathoverflow_312427.pdf`: companion
  mathematical exposition.
- `formalization.yaml`: Palomar `v0.4` formalization metadata
  (<https://submit.palomar-registry.org/>).

## Building

Requires Lean `v4.35.0-rc2` (`lean-toolchain`):

```sh
lake exe cache get
lake build
```

## License

Apache-2.0 (`LICENSE`).
