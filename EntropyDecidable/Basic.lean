module

public import Mathlib

/-!
# Entropy functionals on a finite probability simplex

Setting: a finite set of atoms `Ω` (the joint alphabet), and a finite family of
"marginal maps" `X j : Ω → Y j`. For the usual entropy vector of random variables
`X₁, …, Xₙ` take `Ω = ∏ 𝒳ᵢ`, `J` = nonempty subsets of `Fin n`, `X I` = projection to `X_I`.
Everything below works for arbitrary maps `X j`, i.e. entropies of arbitrary functions of the
atoms.

* `marg f p y`  — pushforward mass of `y` under `f`.
* `ent f p`     — Shannon entropy (nats) of the pushforward, using `Real.negMulLog`.
* `entComb c X p = ∑ j, c j * H(X j)` — a linear combination of entropies.
* `logA c X p k = ∑ j, c j * log (marg (X j) p (X j k))`.

Main result here: the *self-information identity* `entComb c X p = - ∑ k, p k * logA c X p k`.
-/

open Finset Real

@[expose] public section

namespace EntropyDecidable

variable {Ω : Type*} [Fintype Ω]

section Simplex

variable (Ω) in
/-- Probability vectors on `Ω`. (Mathlib's set-valued `stdSimplex` is deprecated.) -/
def probSimplex : Set (Ω → ℝ) := {p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1}

variable (Ω) in
lemma isCompact_probSimplex : IsCompact (probSimplex Ω) := by
  have hsub : probSimplex Ω ⊆ Set.pi Set.univ fun _ => Set.Icc 0 1 := fun p ⟨h0, h1⟩ k _ =>
    ⟨h0 k, h1 ▸ single_le_sum (fun k _ => h0 k) (mem_univ k)⟩
  have hcl : IsClosed (probSimplex Ω) := by
    have : probSimplex Ω = (⋂ k, {p : Ω → ℝ | 0 ≤ p k}) ∩ {p : Ω → ℝ | ∑ k, p k = 1} := by
      ext p; simp [probSimplex]
    rw [this]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

end Simplex

section Marg

variable {β : Type*} [DecidableEq β]

/-- Pushforward of the mass vector `p` along `f`. -/
noncomputable def marg (f : Ω → β) (p : Ω → ℝ) (y : β) : ℝ :=
  ∑ k ∈ univ.filter (fun k => f k = y), p k

lemma marg_add (f : Ω → β) (p v : Ω → ℝ) (y : β) :
    marg f (p + v) y = marg f p y + marg f v y := by
  simp [marg, sum_add_distrib]

lemma marg_smul (f : Ω → β) (a : ℝ) (v : Ω → ℝ) (y : β) :
    marg f (a • v) y = a * marg f v y := by
  simp [marg, mul_sum]

lemma marg_add_smul (f : Ω → β) (p v : Ω → ℝ) (a : ℝ) (y : β) :
    marg f (p + a • v) y = marg f p y + a * marg f v y := by
  rw [marg_add, marg_smul]

lemma marg_nonneg (f : Ω → β) {p : Ω → ℝ} (hp : ∀ k, 0 ≤ p k) (y : β) : 0 ≤ marg f p y :=
  sum_nonneg fun k _ => hp k

/-- A single atom's mass is bounded by the mass of its cell. -/
lemma le_marg (f : Ω → β) {p : Ω → ℝ} (hp : ∀ k, 0 ≤ p k) (k : Ω) : p k ≤ marg f p (f k) :=
  single_le_sum (f := p) (fun i _ => hp i) (by simp)

/-- If a cell has mass zero, every atom in it has mass zero. -/
lemma eq_zero_of_marg_eq_zero (f : Ω → β) {p : Ω → ℝ} (hp : ∀ k, 0 ≤ p k) {k : Ω}
    (h : marg f p (f k) = 0) : p k = 0 :=
  le_antisymm (h ▸ le_marg f hp k) (hp k)

lemma continuous_marg (f : Ω → β) (y : β) : Continuous fun p : Ω → ℝ => marg f p y := by
  unfold marg; fun_prop

/-- Fiberwise regrouping: a sum over cells of `marg · g` is a sum over atoms. -/
lemma sum_marg_mul [Fintype β] (f : Ω → β) (p : Ω → ℝ) (g : β → ℝ) :
    ∑ y, marg f p y * g y = ∑ k, p k * g (f k) := by
  simp only [marg, sum_mul]
  rw [← sum_fiberwise univ f (fun k => p k * g (f k))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun k hk => ?_
  rw [(mem_filter.1 hk).2]

end Marg

section Entropy

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Shannon entropy (in nats) of the pushforward of `p` along `f`. -/
noncomputable def ent (f : Ω → β) (p : Ω → ℝ) : ℝ :=
  ∑ y, negMulLog (marg f p y)

lemma ent_eq (f : Ω → β) (p : Ω → ℝ) :
    ent f p = - ∑ k, p k * log (marg f p (f k)) := by
  rw [ent, ← sum_marg_mul f p (fun y => log (marg f p y)), ← sum_neg_distrib]
  simp [negMulLog]

lemma continuous_ent (f : Ω → β) : Continuous (ent f) := by
  unfold ent
  exact continuous_finsetSum _ fun y _ => continuous_negMulLog.comp (continuous_marg f y)

end Entropy

section Comb

variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- The linear combination of entropies `∑ⱼ cⱼ H(Xⱼ)`. -/
noncomputable def entComb (c : J → ℝ) (X : ∀ j, Ω → Y j) (p : Ω → ℝ) : ℝ :=
  ∑ j, c j * ent (X j) p

/-- `log A_k = ∑ⱼ cⱼ log p_{Xⱼ}(Xⱼ k)`. -/
noncomputable def logA (c : J → ℝ) (X : ∀ j, Ω → Y j) (p : Ω → ℝ) (k : Ω) : ℝ :=
  ∑ j, c j * log (marg (X j) p (X j k))

/-- **Self-information identity.** `∑ⱼ cⱼ H(Xⱼ) = - ∑ₖ pₖ log Aₖ`. Holds for every `p`. -/
theorem entComb_eq_neg_sum_logA (c : J → ℝ) (X : ∀ j, Ω → Y j) (p : Ω → ℝ) :
    entComb c X p = - ∑ k, p k * logA c X p k := by
  simp only [entComb, ent_eq, logA, mul_sum, mul_neg, sum_neg_distrib, neg_inj]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma continuous_entComb (c : J → ℝ) (X : ∀ j, Ω → Y j) : Continuous (entComb c X) := by
  unfold entComb
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_ent (X j))

end Comb

end EntropyDecidable
