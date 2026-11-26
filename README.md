# Bounded-Alphabet Information Inequalities Are Decidable — Lean 4 formalization

Lean 4 / Mathlib formalization accompanying the paper

> G. Pichler, *Bounded-Alphabet Information Inequalities Are Decidable*.

For fixed finite alphabets and rational linear constraints `B p ≤ d` on the joint distribution,
validity of `b ≤ ∑_I c_I H(X_I)` is equivalent to a statement over the real field without `log`
or `exp`. Together with Tarski's theorem, this makes such inequalities decidable.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) and Mathlib
version (`lakefile.toml`, `lake-manifest.json`) are pinned to `v4.35.0`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

A successful build checks all proofs. The build output includes the axioms used by each headline
theorem (see below).

## Where to start

[`EntropyDecidable/Main.lean`](EntropyDecidable/Main.lean) restates the headline theorems with
their full statements, lists the definitions they depend on, and prints their axioms. To check
what is proved, it suffices to read this file and the definitions it lists.

| Paper | Lean (`EntropyDecidable.Main`) |
|---|---|
| Theorem 1 (self-information identity) | `self_information` |
| Theorem 5 (minimizers are critical) | `valid_iff_valid_at_critical` |
| Theorem 6 (exponential-free reformulation) | `valid_iff_semialgebraic`, `valid_iff_semialgebraic_free` |
| Corollary 8 (decidability, relative to Tarski) | `decide_algebraic`, `decide_log_rat`, `decide_rat_log` |
| Proposition 11(ii) (co-NP-hardness reduction) | `hardness_reduction`, `hardness_reduction_decide` |

All of them depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry`.

## What is and is not formalized

* Tarski's theorem enters as a hypothesis: a structure `RealDecisionProcedure` with
  `decide φ = true ↔ ℝ ⊨ φ` for sentences `φ` in the language of rings. The sentences passed to
  it are built by computable definitions (`critFormula`, `decideAlg`). That an implementation
  of `decide` exists is not formalized; one is, e.g., Algorithm 14.3 (General Decision) of
  Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., and quantifier elimination
  for real closed fields is verified in Coq (Cohen–Mahboubi, LMCS 8(1), 2012).
* Not formalized: the Lindemann step of Corollary 8 (the case `b = a + log α` with `a ≠ 0`
  rational), NP-hardness of equal-sum `k`-partition, and the polynomial size of the reduction.

## Files

| File | Content |
|---|---|
| `Basic.lean` | marginals, entropy, linear combinations of entropies, self-information identity |
| `Critical.lean` | feasible polytope, critical points, Lagrange argument |
| `Semialgebraic.lean` | integral data, exponential-free form |
| `RandomVars.lean` | specialization to random variables `X_I` |
| `Definable.lean` | the set of admissible `exp (-b)` is `∅`-definable in the language of rings |
| `Formula.lean` | an explicit, computable first-order formula `critFormula` defining that set |
| `Decision.lean` | decision procedure for information inequalities, given one for the real field |
| `Hardness.lean` | the co-NP-hardness reduction from equal-sum partition |
| `Main.lean` | headline statements and axiom check |

The files `Basic.lean`, `Critical.lean` and `Semialgebraic.lean` work with arbitrary maps
`X j : Ω → Y j` on a finite outcome set `Ω`, so they cover entropies of arbitrary functions of
the outcome. `RandomVars.lean` specializes to `Ω = ∏ i, 𝒳 i` and the projections onto `X_I`.

## Reading the headline statements

All names below are in `EntropyDecidable.Main`.

* **Notation.** Theorems 1 and 5 and Corollary 8 are stated for arbitrary maps
  `X j : Ω → Y j` on a finite outcome set `Ω`, with `entComb c X p = ∑ⱼ cⱼ H(Xⱼ)`. Theorem 6 is
  stated for random variables with joint pmf `p : (∀ i, 𝒳 i) → ℝ`, with `H p I = H(X_I)` and
  `pmarg p I x = p_I(x_I)`. `feas B d` is the feasible polytope `P_{B,d}`, with constraint rows
  indexed by a finite type `ι`. Entropy is in nats, built from Mathlib's `Real.negMulLog`.
* **Theorem 1** (`self_information`). The conclusion is
  `entComb c X p = - ∑ k, p k * logA c X p k` for every `p`, where
  `logA c X p k = ∑ⱼ cⱼ log p_{Xⱼ}(Xⱼ(k))`. On the support of `p`, `logA` is `-g_c`.
* **Theorem 5** (`valid_iff_valid_at_critical`). The conclusion is

  ```lean
  (∀ p ∈ feas B d, b ≤ entComb c X p) ↔
    ∀ p ∈ feas B d, IsCrit c X B d p → b ≤ entComb c X p
  ```

  that is, validity only needs to be checked at critical points. `IsCrit c X B d p` is
  Definition 3 of the paper: there are `ν` and `μ` with `μᵢ (Bᵢ p − dᵢ) = 0` for all rows and
  `logA c X p k = ν + ∑ᵢ μᵢ Bᵢₖ` for all `k` in the support of `p`. Since `logA = -g_c` there,
  the Lean multipliers are the negatives of the paper's `(ν, μ)`.
* **Theorem 6** (`valid_iff_semialgebraic`). For integer `c`, `B`, `d` and real `b`, the
  conclusion is

  ```lean
  (∀ p ∈ feas (fun i x => (B i x : ℝ)) (fun i => (d i : ℝ)),
      b ≤ ∑ I, (c I : ℝ) * H p I) ↔
    ∀ p ∈ feas (fun i x => (B i x : ℝ)) (fun i => (d i : ℝ)),
      ∀ T : ℝ, 0 < T → ∀ t : ι → ℝ, (∀ i, 0 < t i) →
        (∀ i, (t i - 1) * (∑ x, (B i x : ℝ) * p x - d i) = 0) →
        (∀ x, p x ≠ 0 → ∏ I, pmarg p I x ^ c I = T * ∏ i, t i ^ B i x) →
        T * ∏ i, t i ^ d i ≤ exp (-b)
  ```

  that is, validity is equivalent to a statement without `log` and `exp`, in which `b` enters
  only through `exp (-b)`. `T` and `t` play the roles of `e^{-ν}` and `e^{-μ}` in the paper.
  `valid_iff_semialgebraic_free` is the unconstrained case.
* **Corollary 8** (`decide_algebraic`). The conclusion is

  ```lean
  decideAlg D c X B d P ln ld un ud = true ↔
    ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
      b ≤ entComb (fun j => (c j : ℝ)) X p
  ```

  under the hypothesis that `exp (-b)` is the unique root of the integer polynomial `P` in
  `(ln/ld, un/ud)`. That is, `decideAlg D` returns `true` on every valid inequality and `false`
  on every invalid one. Since `decideAlg D` is a computable function, this is decidability,
  relative to `D`.

  Here `D : RealDecisionProcedure` is a decision procedure for the real field:
  `D.decide φ = true ↔ ℝ ⊨ φ` for sentences `φ` in the language of rings. This is how Tarski's
  theorem enters as a hypothesis. `decideAlg` builds the sentence
  `∀ β, (P(β) = 0 ∧ ln/ld < β < un/ud) → Φ_{c,B,d}(β)`, with `Φ_{c,B,d}` written out as an
  explicit first-order formula (`critFormula`, `Formula.lean`), and returns `D.decide` of it.

  Two instances supply `P` and the interval: `decide_log_rat` covers `b = log (num / den)`,
  including linear information inequalities (`b = 0`), and `decide_rat_log` covers
  `b = (k/q) log m`, with `m = 2` giving bounds in bits.
* **Proposition 11(ii)** (`hardness_reduction`, `hardness_reduction_decide`). This formalizes the
  correctness of the reduction from equal-sum `k`-partition behind co-NP-hardness. Let
  `a : Fin m → ℕ` with `S = total a = k T` for some `k, T > 0`. The instance lives on outcomes
  `Fin m × Fin k`, i.e., a pair `(X, Y)`. `feasP a` fixes `p_X = a / S` and `p_Y` uniform, and
  `obj a hk p = S·H(X, Y) − S·H(X) = S·H(Y|X)`. The conclusion of `hardness_reduction` is

  ```lean
  (∀ p ∈ feasP (k := k) a, log 2 ≤ obj a hk p) ↔ ¬ ∃ f : Fin m → Fin k, IsPartition a T f
  ```

  where `IsPartition a T f` says that every class `f⁻¹(y)` has `a`-sum `T`. That is, the
  inequality is valid iff `a` has no equal-sum partition into `k` classes.
  `hardness_reduction_decide` encodes the same instance as integer data in the input format of
  `decideAlg` (outcomes along `finProdFinEquiv`, `2 (m + k)` constraint rows, entries bounded by
  `S`) and shows that `decideAlg D` with `b = log 2` (`P(β) = 2β − 1`) returns `true` iff no
  such partition exists.

## License

MIT, see [`LICENSE`](LICENSE).
