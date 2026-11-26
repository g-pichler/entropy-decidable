module

public import EntropyDecidable.Critical

/-!
# Exponential-free reformulation

For integer data — coefficients `c : J → ℤ`, constraint rows `B : ι → Ω → ℤ`, right-hand
sides `d : ι → ℤ` (rational data reduces to this by clearing denominators) — validity of

  `b ≤ ∑ⱼ cⱼ H(Xⱼ)`  for all distributions `p` with `B p ≤ d`

is equivalent to a statement that mentions only `+`, `*`, `≤`, integer powers and the single
real constant `exp (-b)`:

  for all feasible `p`, all `T > 0`, all `t > 0`:
    if `(tᵢ - 1) * ((B p)ᵢ - dᵢ) = 0` for every `i` (complementary slackness) and
    `∏ⱼ p_{Xⱼ}(Xⱼ k) ^ cⱼ = T * ∏ᵢ tᵢ ^ B i k` for every `k` in the support of `p`,
    then `T * ∏ᵢ tᵢ ^ dᵢ ≤ exp (-b)`.

After clearing the (positive) denominators of the integer powers this is a first-order
sentence over the ordered field `ℝ` with parameter `exp (-b)`. Hence, for `exp (-b)` real
algebraic (e.g. `b = log q`, `q ∈ ℚ_{>0}`), it is decided by Tarski's quantifier elimination.
-/

open Finset Real

@[expose] public section

namespace EntropyDecidable

variable {Ω : Type*} [Fintype Ω]
variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
variable {ι : Type*} [Fintype ι]

lemma exp_intCast_mul (x : ℝ) (n : ℤ) : exp (x * n) = exp x ^ n := by
  rw [exp_mul, rpow_intCast]

/-- `exp (ν + ∑ᵢ μᵢ wᵢ) = exp ν * ∏ᵢ (exp μᵢ) ^ wᵢ`. -/
lemma exp_affine (ν : ℝ) (μ : ι → ℝ) (w : ι → ℤ) :
    exp (ν + ∑ i, μ i * w i) = exp ν * ∏ i, exp (μ i) ^ w i := by
  rw [exp_add, exp_sum]
  simp only [exp_intCast_mul]

omit [∀ j, Fintype (Y j)] in
/-- On the support, `exp (log A_k)` is the (Laurent) monomial `∏ⱼ p_{Xⱼ}(Xⱼ k) ^ cⱼ`. -/
lemma exp_logA (c : J → ℤ) (X : ∀ j, Ω → Y j) {p : Ω → ℝ} (hp : ∀ k, 0 ≤ p k) {k : Ω}
    (hk : p k ≠ 0) :
    exp (logA (fun j => (c j : ℝ)) X p k) = ∏ j, marg (X j) p (X j k) ^ c j := by
  have hpos : ∀ j, 0 < marg (X j) p (X j k) := fun j =>
    lt_of_lt_of_le (lt_of_le_of_ne (hp k) (Ne.symm hk)) (le_marg (X j) hp k)
  rw [logA, exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_comm, exp_intCast_mul, exp_log (hpos j)]

/-- **Main theorem.** Validity of an affine entropy inequality under integer linear inequality
constraints
on the joint distribution, restated without logarithms. -/
theorem valid_iff_semialgebraic (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ)
    (b : ℝ) :
    (∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        b ≤ entComb (fun j => (c j : ℝ)) X p) ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        ∀ T : ℝ, 0 < T → ∀ t : ι → ℝ, (∀ i, 0 < t i) →
          (∀ i, (t i - 1) * (∑ k, (B i k : ℝ) * p k - d i) = 0) →
          (∀ k, p k ≠ 0 → ∏ j, marg (X j) p (X j k) ^ c j = T * ∏ i, t i ^ B i k) →
          T * ∏ i, t i ^ d i ≤ exp (-b) := by
  constructor
  · intro hval p hp T hT t ht hslack hprod
    have hμ : ∀ i, log (t i) * (∑ k, (B i k : ℝ) * p k - d i) = 0 := fun i => by
      rcases mul_eq_zero.1 (hslack i) with h | h
      · simp [show t i = 1 by linarith]
      · simp [h]
    -- multipliers `ν = log T`, `μ = log t`
    have hcrit : ∀ k, p k ≠ 0 →
        logA (fun j => (c j : ℝ)) X p k = log T + ∑ i, log (t i) * (B i k : ℝ) := fun k hk => by
      apply exp_injective
      rw [exp_logA c X hp.1.1 hk, hprod k hk, exp_affine, exp_log hT]
      simp only [exp_log (ht _)]
    have hG := entComb_of_crit hp hμ hcrit
    have hb := hval p hp
    rw [hG] at hb
    have := exp_le_exp.2 (show log T + ∑ i, log (t i) * (d i : ℝ) ≤ -b by linarith)
    rwa [exp_affine, exp_log hT, prod_congr rfl fun i _ => by rw [exp_log (ht i)]] at this
  · intro h
    refine (valid_iff_crit b).2 fun p hp ⟨ν, μ, hμ, hcrit⟩ => ?_
    have hslack : ∀ i, (exp (μ i) - 1) * (∑ k, (B i k : ℝ) * p k - d i) = 0 := fun i => by
      rcases mul_eq_zero.1 (hμ i) with h | h
      · simp [h]
      · simp [h]
    have key := h p hp (exp ν) (exp_pos ν) (fun i => exp (μ i)) (fun i => exp_pos _) hslack
      fun k hk => by rw [← exp_logA c X hp.1.1 hk, hcrit k hk, exp_affine]
    rw [← exp_affine, exp_le_exp] at key
    rw [entComb_of_crit hp hμ hcrit]
    linarith

end EntropyDecidable
