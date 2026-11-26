module

public import EntropyDecidable.Semialgebraic

/-!
# Specialisation to random variables

Random variables `X₀, …, X_{n-1}` with finite alphabets `𝒳 i`. A joint pmf is a function
`p : (∀ i, 𝒳 i) → ℝ`; for `I : Finset (Fin n)` the variable `X_I` is the projection `proj I`,
and `H p I = H(X_I)`. (`H p ∅ = 0`, so including `I = ∅` in sums is harmless.)

Main results:
* `valid_iff_semialgebraic_rv`: affine inequalities `b ≤ ∑_I c_I H(X_I)` under integer linear
  inequality constraints `B p ≤ d` on the joint pmf, restated without logarithms.
* `valid_iff_semialgebraic_rv_free`: the unconstrained case (all joint pmfs).
-/

open Finset Real

@[expose] public section

namespace EntropyDecidable

variable {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)] [∀ i, DecidableEq (𝒳 i)]

/-- Projection of a joint outcome onto the coordinates in `I`. -/
def proj (I : Finset (Fin n)) (ω : ∀ i, 𝒳 i) : ∀ i : I, 𝒳 i := fun i => ω i

/-- `H p I = H(X_I)` (in nats) under the joint pmf `p`. -/
noncomputable def H (p : (∀ i, 𝒳 i) → ℝ) (I : Finset (Fin n)) : ℝ :=
  ent (proj I) p

/-- Marginal `p_I(x_I)` evaluated at the projection of the outcome `ω`. -/
noncomputable def pmarg (p : (∀ i, 𝒳 i) → ℝ) (I : Finset (Fin n)) (ω : ∀ i, 𝒳 i) : ℝ :=
  marg (proj I) p (proj I ω)

variable {ι : Type*} [Fintype ι]

/-- **Main theorem, random-variable form.** For integer coefficients `c`, integer constraint
data `B p ≤ d` on the joint pmf, and real `b`: validity of `b ≤ ∑_I c_I H(X_I)` is equivalent to
an exponential-free statement in `p`, `T`, `t` and the constant `exp (-b)`. -/
theorem valid_iff_semialgebraic_rv (c : Finset (Fin n) → ℤ) (B : ι → (∀ i, 𝒳 i) → ℤ)
    (d : ι → ℤ) (b : ℝ) :
    (∀ p ∈ feas (fun i ω => (B i ω : ℝ)) (fun i => (d i : ℝ)),
        b ≤ ∑ I, (c I : ℝ) * H p I) ↔
      ∀ p ∈ feas (fun i ω => (B i ω : ℝ)) (fun i => (d i : ℝ)),
        ∀ T : ℝ, 0 < T → ∀ t : ι → ℝ, (∀ i, 0 < t i) →
          (∀ i, (t i - 1) * (∑ ω, (B i ω : ℝ) * p ω - d i) = 0) →
          (∀ ω, p ω ≠ 0 → ∏ I, pmarg p I ω ^ c I = T * ∏ i, t i ^ B i ω) →
          T * ∏ i, t i ^ d i ≤ exp (-b) :=
  valid_iff_semialgebraic c (fun I => proj I) B d b

/-- **Unconstrained case.** `b ≤ ∑_I c_I H(X_I)` for all joint pmfs on `∏ 𝒳 i` iff
`T ≤ exp (-b)` whenever `∏_I p_I(ω_I)^{c_I} = T` for all `ω` in the support of `p`. -/
theorem valid_iff_semialgebraic_rv_free (c : Finset (Fin n) → ℤ) (b : ℝ) :
    (∀ p ∈ probSimplex (∀ i, 𝒳 i), b ≤ ∑ I, (c I : ℝ) * H p I) ↔
      ∀ p ∈ probSimplex (∀ i, 𝒳 i), ∀ T : ℝ, 0 < T →
        (∀ ω, p ω ≠ 0 → ∏ I, pmarg p I ω ^ c I = T) → T ≤ exp (-b) := by
  have hfeas : feas (fun (i : Empty) (ω : ∀ i, 𝒳 i) => ((Empty.elim i : ℤ) : ℝ))
      (fun i => ((Empty.elim i : ℤ) : ℝ)) = probSimplex (∀ i, 𝒳 i) := by
    ext p; simp [feas]
  have h := valid_iff_semialgebraic_rv (𝒳 := 𝒳) c (fun (i : Empty) _ => Empty.elim i)
    (fun i => Empty.elim i) b
  rw [hfeas] at h
  rw [h]
  simp only [univ_eq_empty, prod_empty, mul_one]
  exact ⟨fun h p hp T hT hprod => h p hp T hT Empty.elim (fun i => i.elim) (fun i => i.elim) hprod,
    fun h p hp T hT _ _ _ hprod => h p hp T hT hprod⟩

end EntropyDecidable
