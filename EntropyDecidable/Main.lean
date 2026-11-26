module

public import EntropyDecidable.Hardness

/-!
# Main results

This file restates the headline theorems of the library with their full statements, so that a
reader can check what is proved without reading the proofs. Every theorem here is a one-line
appeal to the library. The axioms used are printed at the end of the file.

## Definitions the statements depend on

* `probSimplex Ω` (`Basic.lean`): `{p : Ω → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1}`.
* `marg f p y` (`Basic.lean`): `∑ k with f k = y, p k`, the pushforward of `p` along `f`.
* `ent f p` (`Basic.lean`): `∑ y, Real.negMulLog (marg f p y)`, Shannon entropy in nats.
* `entComb c X p` (`Basic.lean`): `∑ j, c j * ent (X j) p`.
* `logA c X p k` (`Basic.lean`): `∑ j, c j * log (marg (X j) p (X j k))`.
* `feas B d` (`Critical.lean`): `probSimplex Ω ∩ {p | ∀ i, ∑ k, B i k * p k ≤ d i}`.
* `IsCrit c X B d p` (`Critical.lean`): the Lagrange condition of Definition 3 in the paper.
* `proj I`, `H p I`, `pmarg p I ω` (`RandomVars.lean`): for random variables with joint pmf
  `p : (∀ i, 𝒳 i) → ℝ`, `H p I = H(X_I)` and `pmarg p I ω = p_I(ω_I)`.
* `RealDecisionProcedure` (`Decision.lean`): a function
  `decide : Language.ring.Sentence → Bool` with `decide φ = true ↔ ℝ ⊨ φ` (Tarski's theorem
  as a hypothesis).
* `decideAlg`, `logRatPoly`, `ratLogPoly` (`Decision.lean`): computable definitions that build a
  first-order sentence and pass it to the decision procedure.
* `feasP a`, `obj a hk p`, `IsPartition a T f`, `total a` (`Hardness.lean`): the instance of the
  co-NP-hardness reduction, with `obj = S·H(XY) - S·H(X)` and `feasP a` fixing both marginals.
-/

open Finset Real FirstOrder FirstOrder.Language

@[expose] public section

namespace EntropyDecidable.Main

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

section General

variable {Ω : Type*} [Fintype Ω]
variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
variable {ι : Type*} [Fintype ι]

/-- **Theorem 1 (self-information identity).** -/
theorem self_information (c : J → ℝ) (X : ∀ j, Ω → Y j) (p : Ω → ℝ) :
    entComb c X p = - ∑ k, p k * logA c X p k :=
  entComb_eq_neg_sum_logA c X p

/-- **Theorem 5 (minimizers are critical).** Validity of `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on `feas B d` only
needs to be checked at critical points. -/
theorem valid_iff_valid_at_critical (c : J → ℝ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℝ)
    (d : ι → ℝ) (b : ℝ) :
    (∀ p ∈ feas B d, b ≤ entComb c X p) ↔
      ∀ p ∈ feas B d, IsCrit c X B d p → b ≤ entComb c X p :=
  valid_iff_crit (c := c) (X := X) (B := B) (d := d) b

end General

section RandomVariables

variable {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)] [∀ i, DecidableEq (𝒳 i)]
variable {ι : Type*} [Fintype ι]

/-- **Theorem 6 (exponential-free reformulation).** For integer `c`, `B`, `d` and real `b`,
validity of `b ≤ ∑_I c_I H(X_I)` under `B p ≤ d` is equivalent to a statement without `log` and
`exp`, in which `b` only enters through the constant `exp (-b)`. -/
theorem valid_iff_semialgebraic (c : Finset (Fin n) → ℤ) (B : ι → (∀ i, 𝒳 i) → ℤ)
    (d : ι → ℤ) (b : ℝ) :
    (∀ p ∈ feas (fun i x => (B i x : ℝ)) (fun i => (d i : ℝ)),
        b ≤ ∑ I, (c I : ℝ) * H p I) ↔
      ∀ p ∈ feas (fun i x => (B i x : ℝ)) (fun i => (d i : ℝ)),
        ∀ T : ℝ, 0 < T → ∀ t : ι → ℝ, (∀ i, 0 < t i) →
          (∀ i, (t i - 1) * (∑ x, (B i x : ℝ) * p x - d i) = 0) →
          (∀ x, p x ≠ 0 → ∏ I, pmarg p I x ^ c I = T * ∏ i, t i ^ B i x) →
          T * ∏ i, t i ^ d i ≤ exp (-b) :=
  valid_iff_semialgebraic_rv c B d b

/-- **Theorem 6, unconstrained case** (all joint distributions). -/
theorem valid_iff_semialgebraic_free (c : Finset (Fin n) → ℤ) (b : ℝ) :
    (∀ p ∈ probSimplex (∀ i, 𝒳 i), b ≤ ∑ I, (c I : ℝ) * H p I) ↔
      ∀ p ∈ probSimplex (∀ i, 𝒳 i), ∀ T : ℝ, 0 < T →
        (∀ x, p x ≠ 0 → ∏ I, pmarg p I x ^ c I = T) → T ≤ exp (-b) :=
  valid_iff_semialgebraic_rv_free c b

end RandomVariables

section Decision

variable {N r s : ℕ} {Y : Fin s → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- **Corollary 8 (decidability), relative to Tarski's theorem.** If `exp (-b)` is the unique
root of the integer polynomial `P` in `(ln/ld, un/ud)`, then the computable function `decideAlg D`
decides validity of `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on `feas B d`. -/
theorem decide_algebraic (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) (P : Language.ring.Term (Fin 1)) (ln ld un ud : ℕ)
    (b : ℝ) (hb : ∀ β : ℝ,
      (P.realize (fun _ => β) = 0 ∧ (ln : ℝ) < ld * β ∧ ud * β < (un : ℝ)) ↔ β = exp (-b)) :
    decideAlg D c X B d P ln ld un ud = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        b ≤ entComb (fun j => (c j : ℝ)) X p :=
  decideAlg_iff D c X B d P ln ld un ud b hb

/-- **Corollary 8, `b = log (num / den)`.** Includes linear information inequalities
(`num = den = 1`). -/
theorem decide_log_rat (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    decideAlg D c X B d (logRatPoly num den) 0 1 (den + 1) num = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        log (num / den) ≤ entComb (fun j => (c j : ℝ)) X p :=
  decideLogRat_iff D c X B d hnum hden

/-- **Corollary 8, `b = (k/q) log m`.** With `m = 2`, a rational bound in bits. -/
theorem decide_rat_log (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) {k q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    decideAlg D c X B d (ratLogPoly k q m) 0 1 2 1 = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        (k / q : ℝ) * log m ≤ entComb (fun j => (c j : ℝ)) X p :=
  decideRatLog_iff D c X B d hq hm

end Decision

section Hardness

open _root_.EntropyDecidable.Partition

variable {m k : ℕ}

/-- **Proposition 11(ii) (co-NP-hardness), correctness of the reduction.** For `k, T > 0` and
`∑ a = k T`, the inequality `log 2 ≤ S·H(Y|X)` under `p_X = a / S` and `p_Y` uniform is valid iff
`a` has no partition into `k` classes of equal sum `T`. -/
theorem hardness_reduction (a : Fin m → ℕ) (hk : 0 < k) {T : ℕ} (hT : 0 < T)
    (hS : total a = k * T) :
    (∀ p ∈ feasP (k := k) a, log 2 ≤ obj a hk p) ↔ ¬ ∃ f : Fin m → Fin k, IsPartition a T f :=
  valid_iff_no_partition a hk hT hS

/-- **Proposition 11(ii), through the decision procedure.** The encoded instance, with integer
data bounded by `S`, is answered by `decideAlg` with `b = log 2`. -/
theorem hardness_reduction_decide (D : RealDecisionProcedure) (a : Fin m → ℕ) (hk : 0 < k)
    {T : ℕ} (hT : 0 < T) (hS : total a = k * T) :
    decideAlg D (c a) (Xenc hk) (Benc a) (denc a) (ratLogPoly 1 1 2) 0 1 2 1 = true ↔
      ¬ ∃ f : Fin m → Fin k, IsPartition a T f :=
  decide_partition_iff D a hk hT hS

end Hardness

end EntropyDecidable.Main

end

#print axioms EntropyDecidable.Main.self_information
#print axioms EntropyDecidable.Main.valid_iff_valid_at_critical
#print axioms EntropyDecidable.Main.valid_iff_semialgebraic
#print axioms EntropyDecidable.Main.valid_iff_semialgebraic_free
#print axioms EntropyDecidable.Main.decide_algebraic
#print axioms EntropyDecidable.Main.decide_log_rat
#print axioms EntropyDecidable.Main.decide_rat_log
#print axioms EntropyDecidable.Main.hardness_reduction
#print axioms EntropyDecidable.Main.hardness_reduction_decide
