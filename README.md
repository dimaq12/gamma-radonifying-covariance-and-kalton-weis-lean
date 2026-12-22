# Covariance domination, multipliers and square function pairings for Gaussian norms

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/gamma_radonifying_covariance_and_kalton_weis.pdf` by Dmitry Serikov.

The results are classical or follow classical arguments; the paper gives the sources. The scalars are real or complex
throughout, and the standard Gaussian law is normalised by `E |g|² = 1`.

## Results

**Gaussian norms.** For a bounded operator `T` from an inner product space `H` to a normed space `X`, `gammaNorm T` is the
supremum of `(E ‖∑ g_i T e_i‖²)^{1/2}` over all finite orthonormal systems of `H`, with values in `[0, ∞]`.

* Rotational invariance of the Gaussian law, independence of the basis.
* Covariance domination: `‖S* φ‖ ≤ M ‖T* φ‖` for all functionals `φ` implies `S = T V` with `‖V‖ ≤ M`, and
  `gammaNorm S ≤ M · gammaNorm T`. The domain of `T` is an arbitrary Hilbert space; the kernels and ranges are arbitrary.
  For finite Gaussian sums the same holds in `L^p`, `1 ≤ p ≤ ∞`.
* The ideal property, and `gammaNorm T² = ∑ ‖T b_i‖²` for inner product spaces `X` and Hilbert bases `b`.

**Multipliers.** Let `X`, `Y` be Banach spaces and `N : S → L(X, Y)` strongly measurable on a measure space.

* If `N(s)` lies almost everywhere in a γ-bounded set with constant `Γ`, then `F ↦ N F` has the bound `Γ` for the Gaussian
  norms of the operators `g ↦ ∫ g F dμ`, `F ∈ L²(S; X)`. This is the multiplier theorem of Kalton and Weis for functions in
  `L²(S; X)`; their theorem also covers functions outside `L²(S; X)`.
* Conversely, a multiplier bound on `S × {1, …, n}` for all `n` is equivalent to the γ-boundedness of the averages of `N`,
  with the same constant. Testing on `S` alone controls averages over disjoint sets, each used once. For strongly
  continuous `N` on spaces without isolated points the converse, for the values of `N`, is also due to Kalton and Weis.
* For scalar multipliers the optimal constant is the essential supremum.

**Pairings.** The elementary half of trace duality gives `|⟨∑ P_k F_k Q_k x, φ⟩| ≤ Γ · ‖(Q_k x)‖_γ · ‖(P_k* φ)‖_γ`. If
the operators do not commute, the factor `F_k` may not be placed on the left of `P_k`: an example in dimension `n` has
norm `√n` instead of `1`.

**The symbol `M(ξ) = iξ (iξ + A)⁻¹`.** For a linear operator `A`, possibly unbounded:

* `ξ M'(ξ) = M(ξ) (1 − M(ξ))`, and a γ-bound or R-bound `K` of `M` gives the bound `K (1 + K)` for `ξ M'(ξ)`;
* the order `K²` is necessary already for scalars, while the constant is not sharp for scalars;
* the γ-bound extends to `λ = iξ (1 + w)`, `|w| ≤ r`, `r K < 1`, with constant `(1 + r) K / (1 − r K)`; a bound on the
  imaginary axis alone does not imply that `A` is sectorial, nor, if `A` is sectorial, that the angle is at most `π/2`;
* there are operators on `ℓ¹_N` for which `‖M(ξ)‖ ≤ 2` for all `ξ` and `N`, but every γ-bound is at least
  `(3/5) √(2/π) √N` (a finite-dimensional variant of an example of Fackler on `ℓ¹`, with explicit constants).

## What is formalised

| Module | Content |
|---|---|
| `RandomSums` | Gaussian law, `map_gauss_unitary`, `gNorm_eq_of_gram`, `gNorm_matrix_le`, `gNorm_hilbert_sq` |
| `CovarianceDomination` | `gammaNorm`, `gammaNorm_ideal`, `exists_factorisation`, `covariance_domination`, `gammaNorm_sq_eq_hilbertSchmidt` |
| `BoundedFamilies` | `BoundedBy`, sums, products and convex hulls |
| `GammaMultipliers` | `multiplier_bound`, `cell_averages_of_multiplier`, `multiplier_iff_averageBound`, `scalar_multiplier_iff` |
| `SquareFunctionCalculus` | `trace_duality`, `pairing_le`, `norm_le_of_reproducing`, `norm_le_square_function`, `order_counterexample` |
| `ResolventSymbol` | `symbol_deriv`, `symbol_deriv_bound`, `disc_bound`, `scalar_symbol_growth`, `neg_one_example` |
| `TriangularExample` | `norm_symbol_example_le`, `gammaBound_example_ge` |

No statement takes a theorem from the literature as a hypothesis. The following data are parameters:

* in `norm_le_of_reproducing` and `norm_le_square_function`, the families of operators, the reproducing formula and the
  square function estimates; the coordinate projections of a finite-dimensional Hilbert space satisfy them
  (`sum_coordProj`, `gNorm_coordProj`, `gNorm_dual_coordProj`);
* in `ResolventSymbol`, the resolvents on the punctured imaginary axis and the constant `K`; `isResolventAt_example` and
  `neg_one_example` are instances.

## What is not formalised

* The Banach space `γ(H, X)` itself; only its norm is treated. Multipliers are treated for functions in
  `L²(S; X)` only, not for other functions or abstract elements of `γ(L²(S), X)`.
* The `H^∞`-calculus of sectorial operators and the construction of reproducing formulas for them.
* Any statement on maximal regularity. For this one needs UMD spaces and the operator-valued multiplier theorem of Weis.
* The remarks in the paper that are marked as not formalised: multipliers on spaces without atoms and Lebesgue points,
  γ-sectoriality, diagonal operators on `ℓ¹_N`, the exact supremum for scalar symbols, and direct sums of the operators on `ℓ¹_N`.

## Related developments

Covariance domination and R-bounds are also contained in [TauCeti](https://github.com/TauCetiProject/TauCeti), and spaces of
γ-radonifying operators in [formal-papers](https://github.com/google-deepmind/formal-papers). Both are earlier than this
repository, which does not depend on them.

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py
```

The last command compares the declarations in the compiled library with `AxiomAudit.lean` and with the names annotated
in the paper; there are 193 of them. The checks in `scripts/verify_gamma_kalton_weis.py` need numpy and scipy, and their
output is stored next to them. They are floating-point checks; none of them is part of a proof.

## License

Apache-2.0.
