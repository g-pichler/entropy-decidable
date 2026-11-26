module

public import EntropyDecidable.Decision

/-!
# Co-NP-hardness: reduction from equal-sum partition

Instance: positive integers `a : Fin m → ℕ` with `∑ a = S = k * T`. Question: is there
`f : Fin m → Fin k` with `∑_{f x = y} a x = T` for every `y`? (For `k = m / 3` and
`T / 4 < a x < T / 2` this is 3-Partition, strongly NP-complete.)

Reduction: two random variables `X ∈ Fin m`, `Y ∈ Fin k`, constraints `p_X = a / S`,
`p_Y` uniform (integer linear constraints `S·p_X(x) = a x`, `k·p_Y(y) = 1`), and the inequality
`log 2 ≤ S·(H(XY) - H(X)) = S·H(Y|X)`.

* A partition `f` gives the coupling `p(x, f x) = a x / S` with `H(Y|X) = 0`: invalid.
* Conversely, for any feasible `p` let `f x` maximise `p(x, ·)` and `δ` be the mass off the graph
  of `f`. Every off-graph entry is at most half its row, so `H(Y|X) ≥ δ log 2`. Column `y` differs
  from the `f`-load `∑_{f x = y} a x / S` by at most `δ`. If `δ < 1/S`, integrality forces `f`
  to be an exact partition. Hence, with no partition, `S·H(Y|X) ≥ log 2`.

No concavity, extreme points, or total unimodularity are needed.

Main results:
* `valid_iff_no_partition`: validity ⟺ no equal-sum partition (on `Fin m × Fin k`).
* `decide_partition_iff`: the same instance, encoded on `Fin N` atoms and `Fin r` rows, is
  answered by `decideRatLog` with `b = log 2`.
-/

open Finset Real

@[expose] public section

namespace EntropyDecidable


/-! ### Reindexing atoms and constraint rows -/

section Reindex

variable {Ω Ω' ι ι' : Type*} [Fintype Ω] [Fintype Ω']

lemma marg_comp_symm {β : Type*} [DecidableEq β] (e : Ω ≃ Ω') (f : Ω → β) (p : Ω' → ℝ)
    (y : β) : marg (f ∘ e.symm) p y = marg f (p ∘ e) y := by
  simp only [marg, sum_filter]
  rw [← e.sum_comp]
  simp

lemma ent_comp_symm {β : Type*} [Fintype β] [DecidableEq β] (e : Ω ≃ Ω') (f : Ω → β)
    (p : Ω' → ℝ) : ent (f ∘ e.symm) p = ent f (p ∘ e) := by
  simp only [ent, marg_comp_symm]

lemma entComb_comp_symm {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] (e : Ω ≃ Ω') (c : J → ℝ) (X : ∀ j, Ω → Y j) (p : Ω' → ℝ) :
    entComb c (fun j => X j ∘ e.symm) p = entComb c X (p ∘ e) := by
  simp only [entComb, ent_comp_symm]

lemma mem_feas_comp_symm (e : Ω ≃ Ω') (eι : ι ≃ ι') (B : ι → Ω → ℝ) (d : ι → ℝ)
    (p : Ω' → ℝ) :
    p ∈ feas (fun i ω => B (eι.symm i) (e.symm ω)) (fun i => d (eι.symm i)) ↔
      p ∘ e ∈ feas B d := by
  simp only [feas, probSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply]
  rw [← e.sum_comp]
  have hc : ∀ i', ∑ ω', B (eι.symm i') (e.symm ω') * p ω' = ∑ ω, B (eι.symm i') ω * p (e ω) := by
    intro i'; rw [← e.sum_comp]; simp
  simp only [hc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨⟨fun ω => h0 (e ω), h1⟩, fun i => by simpa using h2 (eι i)⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨⟨fun ω' => by simpa using h0 (e.symm ω'), h1⟩, fun i' => h2 _⟩

/-- Validity is invariant under relabelling atoms and constraint rows. -/
lemma valid_comp_symm {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] (e : Ω ≃ Ω') (eι : ι ≃ ι') (B : ι → Ω → ℝ) (d : ι → ℝ)
    (c : J → ℝ) (X : ∀ j, Ω → Y j) (b : ℝ) :
    (∀ p ∈ feas (fun i ω => B (eι.symm i) (e.symm ω)) (fun i => d (eι.symm i)),
        b ≤ entComb c (fun j => X j ∘ e.symm) p) ↔
      ∀ q ∈ feas B d, b ≤ entComb c X q := by
  simp only [mem_feas_comp_symm, entComb_comp_symm]
  constructor
  · intro h q hq
    have := h (q ∘ e.symm) (by simpa [Function.comp_def] using hq)
    simpa [Function.comp_def] using this
  · exact fun h p hp => h _ hp

end Reindex

namespace Partition

variable {m k : ℕ}

/-- Row sum `p_X(x) = ∑_y p(x, y)`. -/
noncomputable def row (p : Fin m × Fin k → ℝ) (x : Fin m) : ℝ := ∑ y, p (x, y)

/-- Column sum `p_Y(y) = ∑_x p(x, y)`. -/
noncomputable def col (p : Fin m × Fin k → ℝ) (y : Fin k) : ℝ := ∑ x, p (x, y)

/-- `S = ∑ₓ a x`. -/
def total (a : Fin m → ℕ) : ℕ := ∑ x, a x

/-- Marginal maps: `X 0` is the joint `(X, Y)`, `X 1` is `X` (as `(x, 0)`). -/
def X (hk : 0 < k) (j : Fin 2) (ω : Fin m × Fin k) : Fin m × Fin k :=
  if j = 0 then ω else (ω.1, ⟨0, hk⟩)

/-- Coefficients of `S·H(XY) - S·H(X)`. -/
def c (a : Fin m → ℕ) (j : Fin 2) : ℤ := if j = 0 then (total a : ℤ) else -(total a : ℤ)

/-- Sign of a constraint row: `0 ↦ +1` (`≤`), `1 ↦ -1` (`≥`). -/
def sgn (b : Fin 2) : ℤ := if b = 0 then 1 else -1

/-- Constraint rows `±S·p_X(x) ≤ ±a x` and `±k·p_Y(y) ≤ ±1`. -/
def B (a : Fin m → ℕ) : (Fin m ⊕ Fin k) × Fin 2 → Fin m × Fin k → ℤ
  | (Sum.inl x, b), ω => sgn b * if ω.1 = x then (total a : ℤ) else 0
  | (Sum.inr y, b), ω => sgn b * if ω.2 = y then (k : ℤ) else 0

/-- Right-hand sides of the constraint rows. -/
def d (a : Fin m → ℕ) : (Fin m ⊕ Fin k) × Fin 2 → ℤ
  | (Sum.inl x, b) => sgn b * a x
  | (Sum.inr _, b) => sgn b

/-- An equal-sum partition of `a` into `k` classes of sum `T`. -/
def IsPartition (a : Fin m → ℕ) (T : ℕ) (f : Fin m → Fin k) : Prop :=
  ∀ y, ∑ x ∈ univ.filter (fun x => f x = y), a x = T

/-- The feasible set of the instance. -/
def feasP (a : Fin m → ℕ) : Set (Fin m × Fin k → ℝ) :=
  feas (fun i ω => (B a i ω : ℝ)) (fun i => (d a i : ℝ))

/-- The objective `S·H(XY) - S·H(X)`. -/
noncomputable def obj (a : Fin m → ℕ) (hk : 0 < k) (p : Fin m × Fin k → ℝ) : ℝ :=
  entComb (fun j => (c a j : ℝ)) (X hk) p

/-! ### Linear constraints -/

lemma sum_ite_fst_mul (p : Fin m × Fin k → ℝ) (x : Fin m) (r : ℝ) :
    ∑ ω : Fin m × Fin k, (if ω.1 = x then r else 0) * p ω = r * row p x := by
  rw [Fintype.sum_prod_type]
  simp [row, ite_mul, mul_sum]

lemma sum_ite_snd_mul (p : Fin m × Fin k → ℝ) (y : Fin k) (r : ℝ) :
    ∑ ω : Fin m × Fin k, (if ω.2 = y then r else 0) * p ω = r * col p y := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp [col, ite_mul, mul_sum]

lemma mem_feasP_iff (a : Fin m → ℕ) (p : Fin m × Fin k → ℝ) :
    p ∈ feasP a ↔ p ∈ probSimplex _ ∧ (∀ x, (total a : ℝ) * row p x = a x) ∧
      (∀ y, (k : ℝ) * col p y = 1) := by
  have key : ∀ i, ∑ ω, (B a i ω : ℝ) * p ω =
      (sgn i.2 : ℝ) * (match i.1 with
        | Sum.inl x => (total a : ℝ) * row p x
        | Sum.inr y => (k : ℝ) * col p y) := by
    rintro ⟨(x | y), b⟩
    · simp only [B, Int.cast_mul, mul_assoc, ← mul_sum]
      push_cast [apply_ite (Int.cast : ℤ → ℝ)]
      rw [sum_ite_fst_mul]
    · simp only [B, Int.cast_mul, mul_assoc, ← mul_sum]
      push_cast [apply_ite (Int.cast : ℤ → ℝ)]
      rw [sum_ite_snd_mul]
  simp only [feasP, feas, Set.mem_inter_iff, Set.mem_ofPred_eq, key]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x => ?_, fun y => ?_⟩
    · have h0 := h (Sum.inl x, 0)
      have h1 := h (Sum.inl x, 1)
      simp [sgn, d] at h0 h1
      linarith
    · have h0 := h (Sum.inr y, 0)
      have h1 := h (Sum.inr y, 1)
      simp [sgn, d] at h0 h1
      linarith
  · rintro ⟨hs, hr, hc⟩
    refine ⟨hs, ?_⟩
    rintro ⟨(x | y), b⟩ <;> fin_cases b <;> simp [sgn, d, hr, hc]

/-! ### The objective is `S·H(Y|X)` -/

lemma marg_id (p : Fin m × Fin k → ℝ) (ω : Fin m × Fin k) :
    marg (fun ω' : Fin m × Fin k => ω') p ω = p ω := by
  simp [marg, filter_eq']

lemma marg_X1 (hk : 0 < k) (p : Fin m × Fin k → ℝ) (ω : Fin m × Fin k) :
    marg (X hk 1) p (X hk 1 ω) = row p ω.1 := by
  have := sum_ite_fst_mul p ω.1 1
  simp only [one_mul] at this
  simp [marg, X, sum_filter, ← this]

lemma obj_eq (a : Fin m → ℕ) (hk : 0 < k) (p : Fin m × Fin k → ℝ) :
    obj a hk p = total a * ∑ ω, p ω * (log (row p ω.1) - log (p ω)) := by
  have h0 : X (m := m) hk 0 = fun ω => ω := by ext1 ω; simp [X]
  simp only [obj, entComb, Fin.sum_univ_two, c, ent_eq, marg_X1]
  rw [h0]
  simp only [marg_id]
  simp [mul_sub, sum_sub_distrib]
  ring

/-! ### Entropy lower bound from the off-graph mass -/

lemma term_nonneg {p r : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) : 0 ≤ p * (log r - log p) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg hp (sub_nonneg.2 (log_le_log h hpr))

lemma term_ge {p r : ℝ} (hp : 0 ≤ p) (hpr : 2 * p ≤ r) : p * log 2 ≤ p * (log r - log p) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  · refine mul_le_mul_of_nonneg_left ?_ hp
    have := log_le_log (by positivity) hpr
    rw [log_mul two_ne_zero h.ne'] at this
    linarith

lemma exists_argmax (hk : 0 < k) (p : Fin m × Fin k → ℝ) :
    ∃ f : Fin m → Fin k, ∀ x y, p (x, y) ≤ p (x, f x) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose f _ hf using fun x => exists_max_image univ (fun y => p (x, y)) univ_nonempty
  exact ⟨f, fun x y => hf x y (mem_univ y)⟩

lemma le_row {p : Fin m × Fin k → ℝ} (hp : ∀ ω, 0 ≤ p ω) (x : Fin m) (y : Fin k) :
    p (x, y) ≤ row p x :=
  single_le_sum (f := fun y => p (x, y)) (fun _ _ => hp _) (mem_univ y)

lemma add_le_row {p : Fin m × Fin k → ℝ} (hp : ∀ ω, 0 ≤ p ω) (x : Fin m) {y y' : Fin k}
    (hne : y ≠ y') : p (x, y) + p (x, y') ≤ row p x := by
  have := sum_le_sum_of_subset_of_nonneg (subset_univ {y, y'})
    (f := fun y => p (x, y)) (fun i _ _ => hp _)
  rwa [sum_pair hne] at this

/-- Mass of `p` off the graph of `f`. -/
noncomputable def off (p : Fin m × Fin k → ℝ) (f : Fin m → Fin k) : ℝ :=
  ∑ ω : Fin m × Fin k, if ω.2 ≠ f ω.1 then p ω else 0

lemma log_two_mul_off_le {p : Fin m × Fin k → ℝ} (hp : ∀ ω, 0 ≤ p ω) {f : Fin m → Fin k}
    (hf : ∀ x y, p (x, y) ≤ p (x, f x)) :
    log 2 * off p f ≤ ∑ ω, p ω * (log (row p ω.1) - log (p ω)) := by
  rw [off, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  obtain ⟨x, y⟩ := ω
  dsimp only
  split_ifs with h
  · rw [mul_comm]
    exact term_ge (hp _) (by linarith [add_le_row hp x h, hf x y])
  · rw [mul_zero]
    exact term_nonneg (hp _) (le_row hp x y)

/-- Column `y` minus the `f`-load of class `y`, bounded by the off-graph mass. -/
lemma abs_dev_le {p : Fin m × Fin k → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Fin m → Fin k) (y : Fin k) :
    |∑ ω : Fin m × Fin k, ((if f ω.1 = y then (1 : ℝ) else 0) - (if ω.2 = y then 1 else 0)) *
      p ω| ≤ off p f := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  by_cases h1 : f ω.1 = y <;> by_cases h2 : ω.2 = y
  · simp [h1, h2]
  · simp [h1, h2, abs_of_nonneg (hp ω)]
  · have : ¬ y = f ω.1 := fun h => h1 h.symm
    simp [h1, h2, this, abs_of_nonneg (hp ω)]
  · simp only [h1, h2, ite_false, sub_self, zero_mul, abs_zero]
    split_ifs
    · exact hp ω
    · exact le_rfl

/-! ### The two directions -/

theorem log_two_le_obj (a : Fin m → ℕ) (hk : 0 < k) {T : ℕ} (hS : total a = k * T)
    (hno : ¬ ∃ f : Fin m → Fin k, IsPartition a T f) {p : Fin m × Fin k → ℝ}
    (hp : p ∈ feasP a) : log 2 ≤ obj a hk p := by
  obtain ⟨⟨hp0, -⟩, hr, hc⟩ := (mem_feasP_iff a p).1 hp
  obtain ⟨f, hf⟩ := exists_argmax hk p
  obtain ⟨y, hy⟩ : ∃ y, ∑ x ∈ univ.filter (fun x => f x = y), a x ≠ T := by
    by_contra h
    push Not at h
    exact hno ⟨f, h⟩
  set S : ℝ := (total a : ℝ)
  have hS' : S = k * T := by simp [S, hS]
  -- the deviation identity
  have hdev : ((∑ x ∈ univ.filter (fun x => f x = y), a x : ℕ) : ℝ) - T =
      S * ∑ ω : Fin m × Fin k,
        ((if f ω.1 = y then (1 : ℝ) else 0) - (if ω.2 = y then 1 else 0)) * p ω := by
    have h1 : ∑ ω : Fin m × Fin k, (if f ω.1 = y then (1 : ℝ) else 0) * p ω =
        ∑ x, (if f x = y then (1 : ℝ) else 0) * row p x := by
      rw [Fintype.sum_prod_type]
      simp [row, mul_sum]
    have h2 := sum_ite_snd_mul p y 1
    simp only [sub_mul, sum_sub_distrib, h1, h2, mul_sub, mul_sum, one_mul]
    rw [Nat.cast_sum, sum_filter]
    have h3 : ∀ x, S * ((if f x = y then (1 : ℝ) else 0) * row p x) =
        ((if f x = y then a x else 0 : ℕ) : ℝ) := by
      intro x
      split_ifs <;> simp [← hr x]
    simp only [h3, Nat.cast_ite, Nat.cast_zero]
    rw [hS', mul_assoc, mul_comm (T : ℝ), ← mul_assoc, hc y, one_mul]
  have hone : (1 : ℝ) ≤ S * off p f := by
    have hz : (1 : ℝ) ≤ |((∑ x ∈ univ.filter (fun x => f x = y), a x : ℕ) : ℝ) - T| := by
      have : ((∑ x ∈ univ.filter (fun x => f x = y), a x : ℕ) : ℤ) - T ≠ 0 :=
        sub_ne_zero.2 (by exact_mod_cast hy)
      have := Int.one_le_abs this
      exact_mod_cast this
    rw [hdev, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ S)] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (abs_dev_le hp0 f y) (by positivity))
  rw [obj_eq]
  calc log 2 = log 2 * 1 := (mul_one _).symm
    _ ≤ log 2 * (S * off p f) := mul_le_mul_of_nonneg_left hone (log_nonneg one_le_two)
    _ = S * (log 2 * off p f) := by ring
    _ ≤ S * ∑ ω, p ω * (log (row p ω.1) - log (p ω)) :=
        mul_le_mul_of_nonneg_left (log_two_mul_off_le hp0 hf) (by positivity)

/-- The coupling supported on the graph of `f`. -/
noncomputable def coupling (a : Fin m → ℕ) (f : Fin m → Fin k) (ω : Fin m × Fin k) : ℝ :=
  if f ω.1 = ω.2 then (a ω.1 : ℝ) / total a else 0

lemma row_coupling (a : Fin m → ℕ) (f : Fin m → Fin k) (x : Fin m) :
    row (coupling a f) x = a x / total a := by
  simp [row, coupling]

theorem obj_coupling_lt (a : Fin m → ℕ) (hk : 0 < k) {T : ℕ} (hT : 0 < T)
    (hS : total a = k * T) {f : Fin m → Fin k} (hf : IsPartition a T f) :
    coupling a f ∈ feasP a ∧ obj a hk (coupling a f) < log 2 := by
  have hSpos : (0 : ℝ) < total a := by rw [hS]; positivity
  refine ⟨(mem_feasP_iff a _).2 ⟨⟨fun ω => ?_, ?_⟩, fun x => ?_, fun y => ?_⟩, ?_⟩
  · unfold coupling; split_ifs <;> positivity
  · rw [Fintype.sum_prod_type]
    have := fun x => row_coupling a f x
    simp only [row] at this
    simp only [this, ← sum_div]
    rw [total, Nat.cast_sum] at hSpos ⊢
    exact div_self hSpos.ne'
  · rw [row_coupling]; field_simp
  · have : col (coupling a f) y = ((∑ x ∈ univ.filter (fun x => f x = y), a x : ℕ) : ℝ) /
        total a := by
      simp [col, coupling, sum_filter, sum_div, ite_div]
    rw [this, hf y, hS]
    have : (0 : ℝ) < T := by exact_mod_cast hT
    push_cast
    field_simp
  · rw [obj_eq]
    have : ∑ ω, coupling a f ω * (log (row (coupling a f) ω.1) - log (coupling a f ω)) = 0 := by
      refine sum_eq_zero fun ω _ => ?_
      rw [row_coupling]
      unfold coupling
      split_ifs <;> simp
    rw [this, mul_zero]
    exact log_pos one_lt_two

/-- **Correctness of the reduction.** For `k, T > 0` and `∑ a = k T`, the inequality
`log 2 ≤ S·H(Y|X)` under `p_X = a / S`, `p_Y` uniform is valid iff `a` has no equal-sum
partition into `k` classes. -/
theorem valid_iff_no_partition (a : Fin m → ℕ) (hk : 0 < k) {T : ℕ} (hT : 0 < T)
    (hS : total a = k * T) :
    (∀ p ∈ feasP (k := k) a, log 2 ≤ obj a hk p) ↔ ¬ ∃ f : Fin m → Fin k, IsPartition a T f := by
  constructor
  · rintro h ⟨f, hf⟩
    obtain ⟨hmem, hlt⟩ := obj_coupling_lt a hk hT hS hf
    exact (h _ hmem).not_gt hlt
  · exact fun hno p hp => log_two_le_obj a hk hS hno hp


/-! ### The encoded instance and the decision procedure -/

/-- Row index equivalence `(Fin m ⊕ Fin k) × Fin 2 ≃ Fin ((m + k) * 2)`. -/
def rowEquiv (m k : ℕ) : (Fin m ⊕ Fin k) × Fin 2 ≃ Fin ((m + k) * 2) :=
  (finSumFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Encoded marginal maps on `Fin (m * k)` atoms. -/
def Xenc (hk : 0 < k) (j : Fin 2) : Fin (m * k) → Fin m × Fin k :=
  X hk j ∘ finProdFinEquiv.symm

/-- Encoded constraint matrix (`(m + k) * 2` rows, `m * k` columns). -/
def Benc (a : Fin m → ℕ) (i : Fin ((m + k) * 2)) (n : Fin (m * k)) : ℤ :=
  B a ((rowEquiv m k).symm i) (finProdFinEquiv.symm n)

/-- Encoded right-hand side. -/
def denc (a : Fin m → ℕ) (i : Fin ((m + k) * 2)) : ℤ :=
  d a ((rowEquiv m k).symm i)

/-- **The reduction, run through the decision procedure.** The bounded-alphabet instance
`(c a, Xenc, Benc a, denc a)` with `b = log 2` is a computable function of `a` with
`m k` atoms, `2 (m + k)` rows and integer entries bounded by `S`, i.e. polynomial in the unary
size of `a`. Its validity is decided by `decideRatLog`, and it is valid iff `a` has no
equal-sum partition into `k` classes of sum `T`. Since 3-Partition is strongly NP-complete, the
validity problem is strongly co-NP-hard. -/
theorem decide_partition_iff (D : RealDecisionProcedure) (a : Fin m → ℕ) (hk : 0 < k) {T : ℕ}
    (hT : 0 < T) (hS : total a = k * T) :
    decideAlg D (c a) (Xenc hk) (Benc a) (denc a) (ratLogPoly 1 1 2) 0 1 2 1 = true ↔
      ¬ ∃ f : Fin m → Fin k, IsPartition a T f := by
  rw [decideRatLog_iff D _ _ _ _ (k := 1) (q := 1) (m := 2) one_pos two_pos]
  have h := valid_comp_symm (Y := fun _ : Fin 2 => Fin m × Fin k) finProdFinEquiv (rowEquiv m k)
    (fun i ω => (B a i ω : ℝ)) (fun i => (d a i : ℝ)) (fun j => (c a j : ℝ)) (X hk) (log 2)
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_ofNat]
  exact h.trans (valid_iff_no_partition a hk hT hS)

end Partition

end EntropyDecidable
