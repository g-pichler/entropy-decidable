module

public import EntropyDecidable.Basic

/-!
# Minima of entropy combinations are Lagrange critical points

Feasible set: distributions `p` on `Ω` satisfying linear constraints `∑ₖ B i k * p k ≤ d i`
(equalities are expressed as two inequalities).

A feasible `p` is *critical* if on its support `log A_k` is an affine combination of the
constraint rows: `log A_k = ν + ∑ᵢ μᵢ B i k` for all `k` with `p k ≠ 0`, where `μᵢ = 0` for
every inactive row (complementary slackness `μᵢ * (∑ₖ B i k * p k - d i) = 0`). No sign
condition on `μ` is needed.

Main results:
* `entComb_of_crit`: at a critical point, `∑ⱼ cⱼ H(Xⱼ) = -(ν + ∑ᵢ μᵢ dᵢ)`.
* `isCrit_of_isMinOn`: a minimiser over the feasible set is critical.
* `valid_iff_crit`: `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on the feasible set iff it holds at critical points.
-/

open Finset Real Filter Topology

@[expose] public section

namespace EntropyDecidable

variable {Ω : Type*} [Fintype Ω]
variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
variable {ι : Type*} [Fintype ι]

/-- Distributions on `Ω` satisfying the linear constraints `B p ≤ d`. -/
def feas (B : ι → Ω → ℝ) (d : ι → ℝ) : Set (Ω → ℝ) :=
  probSimplex Ω ∩ {p | ∀ i, ∑ k, B i k * p k ≤ d i}

/-- Lagrange criticality on the support of `p` (multiplier `ν` for `∑ p = 1`, `μ` for `B p ≤ d`,
vanishing on inactive rows). -/
def IsCrit (c : J → ℝ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℝ) (d : ι → ℝ) (p : Ω → ℝ) : Prop :=
  ∃ ν : ℝ, ∃ μ : ι → ℝ, (∀ i, μ i * (∑ k, B i k * p k - d i) = 0) ∧
    ∀ k, p k ≠ 0 → logA c X p k = ν + ∑ i, μ i * B i k

omit [Fintype ι] in
lemma isCompact_feas (B : ι → Ω → ℝ) (d : ι → ℝ) : IsCompact (feas B d) := by
  refine (isCompact_probSimplex Ω).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

/-- Value at a critical point. -/
theorem entComb_of_crit {c : J → ℝ} {X : ∀ j, Ω → Y j} {B : ι → Ω → ℝ} {d : ι → ℝ}
    {p : Ω → ℝ} (hp : p ∈ feas B d) {ν : ℝ} {μ : ι → ℝ}
    (hμ : ∀ i, μ i * (∑ k, B i k * p k - d i) = 0)
    (h : ∀ k, p k ≠ 0 → logA c X p k = ν + ∑ i, μ i * B i k) :
    entComb c X p = -(ν + ∑ i, μ i * d i) := by
  obtain ⟨⟨-, hsum⟩, -⟩ := hp
  rw [entComb_eq_neg_sum_logA, neg_inj]
  have : ∀ k, p k * logA c X p k = p k * (ν + ∑ i, μ i * B i k) := fun k => by
    by_cases hk : p k = 0
    · simp [hk]
    · rw [h k hk]
  simp only [this, mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul, add_right_inj, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : μ i * ∑ k, B i k * p k = μ i * d i := by linear_combination hμ i
  rw [← hi, mul_sum]
  exact sum_congr rfl fun k _ => by ring

section Deriv

/-- If a cell has mass zero, a direction vanishing off the support has zero mass there too. -/
lemma marg_eq_zero_of_marg_eq_zero {β : Type*} [DecidableEq β] (f : Ω → β) {p v : Ω → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hv : ∀ k, p k = 0 → v k = 0) {y : β} (h : marg f p y = 0) :
    marg f v y = 0 := by
  refine sum_eq_zero fun k hk => hv k ?_
  have hk := (mem_filter.1 hk).2
  exact eq_zero_of_marg_eq_zero f hp (hk ▸ h)

lemma hasDerivAt_negMulLog_line {m w : ℝ} (h : m = 0 → w = 0) :
    HasDerivAt (fun t : ℝ => negMulLog (m + t * w)) ((-log m - 1) * w) 0 := by
  by_cases hm : m = 0
  · simp [hm, h hm, hasDerivAt_const]
  · have h1 : HasDerivAt (fun t : ℝ => m + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add m
    have h2 := (hasDerivAt_negMulLog (x := m + 0 * w) (by simpa using hm)).comp (0 : ℝ) h1
    simpa [Function.comp_def] using h2

/-- Directional derivative of `∑ⱼ cⱼ H(Xⱼ)` along `v` at `p`, for `v` vanishing off `supp p`. -/
theorem hasDerivAt_entComb_line (c : J → ℝ) (X : ∀ j, Ω → Y j) {p v : Ω → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hv : ∀ k, p k = 0 → v k = 0) :
    HasDerivAt (fun t : ℝ => entComb c X (p + t • v))
      (-(∑ k, v k * logA c X p k) - (∑ j, c j) * ∑ k, v k) 0 := by
  have key : ∀ j, HasDerivAt (fun t : ℝ => ent (X j) (p + t • v))
      (∑ y, (-log (marg (X j) p y) - 1) * marg (X j) v y) 0 := fun j => by
    simp only [ent, marg_add_smul]
    exact HasDerivAt.fun_sum fun y _ =>
      hasDerivAt_negMulLog_line (marg_eq_zero_of_marg_eq_zero (X j) hp hv)
  have hsum := HasDerivAt.fun_sum (u := univ) fun j _ => (key j).const_mul (c j)
  refine hsum.congr_deriv ?_
  have inner : ∀ j, ∑ y, (-log (marg (X j) p y) - 1) * marg (X j) v y =
      ∑ k, v k * (-log (marg (X j) p (X j k)) - 1) := fun j => by
    rw [← sum_marg_mul (X j) v (fun y => -log (marg (X j) p y) - 1)]
    exact sum_congr rfl fun y _ => by ring
  simp only [inner, logA]
  calc ∑ j, c j * ∑ k, v k * (-log (marg (X j) p (X j k)) - 1)
      = ∑ j, ∑ k, (-(v k * (c j * log (marg (X j) p (X j k)))) - c j * v k) :=
        sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [sum_mul_sum]
        simp only [sum_sub_distrib, sum_neg_distrib, mul_sum]
        rw [sum_comm (f := fun j k => v k * (c j * log (marg (X j) p (X j k))))]

end Deriv

section Lagrange

variable {c : J → ℝ} {X : ∀ j, Ω → Y j} {B : ι → Ω → ℝ} {d : ι → ℝ}

/-- Moving from a feasible `p` along a direction that vanishes off `supp p`, preserves the total
mass and preserves the active constraints stays feasible for small times. -/
lemma eventually_mem_feas {p v : Ω → ℝ} (hp : p ∈ feas B d) (hv0 : ∀ k, p k = 0 → v k = 0)
    (hvs : ∑ k, v k = 0) (hvB : ∀ i, ∑ k, B i k * p k = d i → ∑ k, B i k * v k = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ feas B d := by
  obtain ⟨⟨hnn, hsum⟩, hB⟩ := hp
  have hpos : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ p k + t * v k := fun k => by
    by_cases hk : p k = 0
    · exact Eventually.of_forall fun t => by simp [hk, hv0 k hk]
    · have hlt : 0 < p k := lt_of_le_of_ne (hnn k) (Ne.symm hk)
      have hc : Continuous fun t : ℝ => p k + t * v k := by fun_prop
      have ht : Tendsto (fun t : ℝ => p k + t * v k) (𝓝 0) (𝓝 (p k)) := by
        simpa using hc.tendsto 0
      exact (ht.eventually_const_lt hlt).mono fun t ht => ht.le
  have hrow : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∑ k, B i k * (p k + t * v k) ≤ d i := fun i => by
    have hexp : ∀ t : ℝ, ∑ k, B i k * (p k + t * v k) =
        ∑ k, B i k * p k + t * ∑ k, B i k * v k := fun t => by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    simp only [hexp]
    by_cases hi : ∑ k, B i k * p k = d i
    · exact Eventually.of_forall fun t => by simp [hi, hvB i hi]
    · have hlt : ∑ k, B i k * p k < d i := lt_of_le_of_ne (hB i) hi
      have hc : Continuous fun t : ℝ => ∑ k, B i k * p k + t * ∑ k, B i k * v k := by fun_prop
      have ht : Tendsto (fun t : ℝ => ∑ k, B i k * p k + t * ∑ k, B i k * v k) (𝓝 0)
          (𝓝 (∑ k, B i k * p k)) := by
        simpa using hc.tendsto 0
      exact (ht.eventually_lt_const hlt).mono fun t ht => ht.le
  filter_upwards [eventually_all.2 hpos, eventually_all.2 hrow] with t ht hr
  refine ⟨⟨fun k => by simpa using ht k, ?_⟩, fun i => ?_⟩
  · simp [sum_add_distrib, ← mul_sum, hsum, hvs]
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hr i

/-- The linear form `v ↦ ∑ₖ w k * v k`. -/
noncomputable def wsum (w : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, w k • LinearMap.proj k

@[simp] lemma wsum_apply (w v : Ω → ℝ) : wsum w v = ∑ k, w k * v k := by
  simp [wsum]

/-- **Lagrange.** A minimiser of `∑ⱼ cⱼ H(Xⱼ)` over the feasible set is critical. -/
theorem isCrit_of_isMinOn {p : Ω → ℝ} (hp : p ∈ feas B d)
    (hmin : IsMinOn (entComb c X) (feas B d) p) : IsCrit c X B d p := by
  classical
  -- constraint forms: coordinates off the support, the rows of `B`, and the total mass
  -- active rows only: inactive constraints have slack
  let P : ι → Prop := fun i => ∑ k, B i k * p k = d i
  let L : {k // p k = 0} ⊕ ({i // P i} ⊕ Unit) → (Ω → ℝ) →ₗ[ℝ] ℝ
    | Sum.inl k => LinearMap.proj (k : Ω)
    | Sum.inr (Sum.inl i) => wsum (B i)
    | Sum.inr (Sum.inr _) => wsum 1
  have hker : ⨅ a, LinearMap.ker (L a) ≤ LinearMap.ker (wsum (logA c X p)) := by
    intro v hv
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
    have hv0 : ∀ k, p k = 0 → v k = 0 := fun k hk => hv (Sum.inl ⟨k, hk⟩)
    have hvB : ∀ i, P i → ∑ k, B i k * v k = 0 := fun i hi => by
      simpa [L] using hv (Sum.inr (Sum.inl ⟨i, hi⟩))
    have hvs : ∑ k, v k = 0 := by simpa [L] using hv (Sum.inr (Sum.inr ()))
    have hloc : IsLocalMin (fun t : ℝ => entComb c X (p + t • v)) 0 := by
      filter_upwards [eventually_mem_feas hp hv0 hvs hvB] with t ht
      simpa using hmin ht
    have hd := hloc.hasDerivAt_eq_zero
      (hasDerivAt_entComb_line c X hp.1.1 hv0)
    simp only [hvs, mul_zero, sub_zero, neg_eq_zero] at hd
    simpa [LinearMap.mem_ker, mul_comm] using hd
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker hker)
  let μ : ι → ℝ := fun i => if h : P i then a (Sum.inr (Sum.inl ⟨i, h⟩)) else 0
  refine ⟨a (Sum.inr (Sum.inr ())), μ, fun i => ?_, fun k hk => ?_⟩
  · by_cases h : P i
    · simp [μ, h, show ∑ k, B i k * p k = d i from h]
    · simp [μ, h]
  have hne : ∀ x : {k' // p k' = 0}, (x : Ω) ≠ k := fun x h => hk (h ▸ x.2)
  have hμ : ∑ i, μ i * B i k = ∑ s : {i // P i}, a (Sum.inr (Sum.inl s)) * B s k := by
    calc ∑ i, μ i * B i k = ∑ i ∈ univ.filter P, μ i * B i k := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases h : P i
          · have h' : ∑ k, B i k * p k = d i := h
            simp [μ, h, h']
          · simp [μ, h]
      _ = ∑ s : {i // P i}, μ s * B s k := sum_subtype _ (by simp) _
      _ = _ := sum_congr rfl fun s _ => by simp [μ, s.2]
  have := LinearMap.congr_fun ha (Pi.single k 1)
  simp [Fintype.sum_sum_type, L, Pi.single_apply, hne] at this
  rw [hμ, ← this, add_comm]

/-- **Reduction to critical points.** -/
theorem valid_iff_crit (b : ℝ) :
    (∀ p ∈ feas B d, b ≤ entComb c X p) ↔
      ∀ p ∈ feas B d, IsCrit c X B d p → b ≤ entComb c X p := by
  refine ⟨fun h p hp _ => h p hp, fun h q hq => ?_⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_feas B d).exists_isMinOn ⟨q, hq⟩
    (continuous_entComb c X).continuousOn
  exact (h p hp (isCrit_of_isMinOn hp hmin)).trans (hmin hq)

end Lagrange

end EntropyDecidable
