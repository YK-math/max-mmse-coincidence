# The maximal MMSE under one constraint touches the Gaussian bound only at zero

A Lean 4 proof that, in every finite dimension, the max-MMSE problem of A. Dytso, R. Bustin,
D. Tuninetti, N. Devroye, H. V. Poor and S. Shamai (Shitz) has no interval on which the constrained
maximum equals the unconstrained one.

## Result

For a random vector `X` in `ℝⁿ` let `mmse(X, t) = (1/n) E‖X - E[X | √t X + Z]‖²`, where `Z` is a standard Gaussian
vector independent of `X`. Fix `n ≥ 1`, `s > 0` and `0 < β < 1`, and let

`Mₙ(u) = sup { mmse(X, u) : E‖X‖² ≤ n, mmse(X, s) ≤ β/(1 + βs) }`.

Without the second constraint the supremum is `1/(1 + u)`. The theorems are in the namespace `MaxMMSE`.

- **The profile**, `maxMMSE_profile`.
  - `Mₙ(0) = 1`;
  - `β/(1 + βu) ≤ Mₙ(u) < 1/(1 + u)` for `0 < u < s`;
  - `Mₙ(u) = β/(1 + βu)` for `u ≥ s`.
- **No interval of coincidence**, `coincidence_iff`. For `a ≥ 0`, one has `Mₙ(u) = 1/(1 + u)` for all `u` in `[0, a]` if
  and only if `a = 0`.
- `mmse_gaussian` and `maxMMSE_isLUB` check the definitions: a Gaussian input of power `b` has error `b/(1 + bt)`, and
  the supremum is a genuine least upper bound of a nonempty bounded set.

Equation (14) of [arXiv:1603.07628](https://arxiv.org/abs/1603.07628) describes `Mₙ` as equal to `1/(1 + u)` up to a point
`snr_L`, which the authors seek to characterize, and equation (16) defines the width of the phase transition as
`snr₀ - snr_L`. The theorem says that the actual point is `snr_L = 0`, so that this width is `snr₀` in every
dimension. If an interval of positive length is meant, then no such interval exists.

## What is not proved

- The function `Mₙ` is not computed on `0 < u < s`, and no quantitative lower bound for `1/(1 + u) - Mₙ(u)` is stated.
- The theorem does not contradict the bounds of arXiv:1603.07628. The upper bounds there meet at a point which
  approaches `snr₀` as `n → ∞`; that computation concerns the bounds, not the function `Mₙ` itself.
- The limit `n → ∞`, the shape of `Mₙ` in the critical window of width `n^(-1/2)`, and the case `β = 0` or `β = 1` are not
  covered.
- The part `u ≥ s` is already Proposition 3 and equation (12) of arXiv:1603.07628. It is included for completeness.

## Relation to earlier work

- The problem: A. Dytso, R. Bustin, D. Tuninetti, N. Devroye, H. V. Poor, S. Shamai (Shitz), *On Communication through
  a Gaussian Channel with an MMSE Disturbance Constraint*, [arXiv:1603.07628](https://arxiv.org/abs/1603.07628),
  Definition 2 and equations (11)-(16).
- Improved upper bounds by the same authors: [arXiv:1607.01461](https://arxiv.org/abs/1607.01461).

A limited search in December 2026 found no earlier proof of the statement for `0 < u < s` and no earlier Lean
formalization. MathSciNet and zbMATH were not searched. This does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `Space n` | the Euclidean space `ℝⁿ` |
| `joint P` | the law of `(X, Z)`, with `X` of law `P` |
| `obs t` | the observation `√t X + Z` |
| `mmse P t` | the error per coordinate, defined with Mathlib's conditional expectation |
| `Admissible n s β P` | `P` is a probability measure with `E‖X‖² ≤ n` and error at most `β/(1 + sβ)` at `s` |
| `maxMMSE n s β u` | the supremum `Mₙ(u)` |

## Method

- **Elementary bounds.** The conditional expectation is the best estimator. Linear estimators give `mmse ≤ 1/(1 + u)`, a
  rotation of two independent Gaussian vectors gives the value for Gaussian inputs, and combining two independent
  observations gives the bound for `u ≥ s`. (`Basic.lean`, `Noise.lean`, `Bounds.lean`, `Combine.lean`)
- **The value at zero.** Inputs concentrated at `0` with two rare large values have full power and a small error at `s`.
  (`Origin.lean`)
- **Rigidity.** If the error at one `u > 0` is within `ε` of `1/(1 + u)`, then the error of the best linear estimator is
  almost uncorrelated with every bounded function of the observation. For exponentials this is an approximate differential
  equation for the characteristic function of `X`, which is therefore close to that of a standard Gaussian vector.
  (`Rigidity.lean`)
- **Semicontinuity.** An upper bound for the error at `s` passes to weak limits. (`Density.lean`)
- **Conclusion.** If `Mₙ(u) = 1/(1 + u)`, a maximizing sequence converges weakly to the standard Gaussian law by Lévy's
  continuity theorem. The constraint would give `1/(1 + s) ≤ β/(1 + βs)`, which is false for `β < 1`. (`Main.lean`)

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `MaxMMSE/`: the development, using only Mathlib. `Main.lean` contains the theorems.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorem and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6 (Anthropic) replaced the
weak compactness argument by the quantitative one above, wrote the Lean development and the public statements, and
prepared this repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
