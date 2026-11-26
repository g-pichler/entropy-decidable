module

public import EntropyDecidable.RandomVars
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.ModelTheory.Definability

/-!
# The validity condition is a parameter-free definable set

`valid_iff_semialgebraic` rewrites validity of `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on `feas B d` as a condition on
the single real number `exp (-b)`. Here we package that condition as a set `critSet c X B d ⊆ ℝ`
and prove that it is definable **without parameters** in the first-order language of rings
(Mathlib's `Language.ring`, interpreted in `ℝ`), using Mathlib's `Set.Definable`.

The order is not part of `Language.ring`; it is definable in `ℝ` via `x ≤ y ↔ ∃ z, y = x + z²`.
By Tarski–Seidenberg, `∅`-definable subsets of `ℝ` are finite unions of points and intervals
with real algebraic endpoints; that step is not formalised here.

Main results:
* `critSet_definable`: `critSet c X B d` is `∅`-definable in `(ℝ, +, ·, -, 0, 1)`.
* `valid_iff_mem_critSet`: validity holds iff `exp (-b) ∈ critSet c X B d`.
* `exists_definable_rv`: for random variables, there is a `∅`-definable `S ⊆ ℝ` such that, for
  every `b`, `b ≤ ∑_I c_I H(X_I)` holds on all feasible joint pmfs iff `exp (-b) ∈ S`.
-/

open Finset Real FirstOrder FirstOrder.Language FirstOrder.Ring

@[expose] public section

namespace EntropyDecidable

attribute [local instance] compatibleRingOfRing

/-! ### Polynomial functions and parameter-free definability -/

section Toolkit

variable {α : Type*}

/-- `f` is given by a polynomial with integer coefficients in the coordinates. -/
def IsPoly (f : (α → ℝ) → ℝ) : Prop :=
  ∃ q : FreeCommRing α, ∀ v, f v = FreeCommRing.lift v q

namespace IsPoly

lemma var (a : α) : IsPoly fun v : α → ℝ => v a :=
  ⟨FreeCommRing.of a, fun v => by simp⟩

lemma intCast (n : ℤ) : IsPoly fun _ : α → ℝ => (n : ℝ) :=
  ⟨n, fun _ => by simp⟩

lemma zero : IsPoly fun _ : α → ℝ => (0 : ℝ) :=
  ⟨0, fun _ => by simp⟩

lemma one : IsPoly fun _ : α → ℝ => (1 : ℝ) :=
  ⟨1, fun _ => by simp⟩

lemma add {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun v => f v + g v := by
  obtain ⟨q, hq⟩ := hf; obtain ⟨r, hr⟩ := hg
  exact ⟨q + r, fun v => by simp [hq, hr]⟩

lemma sub {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun v => f v - g v := by
  obtain ⟨q, hq⟩ := hf; obtain ⟨r, hr⟩ := hg
  exact ⟨q - r, fun v => by simp [hq, hr]⟩

lemma mul {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun v => f v * g v := by
  obtain ⟨q, hq⟩ := hf; obtain ⟨r, hr⟩ := hg
  exact ⟨q * r, fun v => by simp [hq, hr]⟩

lemma pow {f : (α → ℝ) → ℝ} (hf : IsPoly f) (n : ℕ) : IsPoly fun v => f v ^ n := by
  obtain ⟨q, hq⟩ := hf
  exact ⟨q ^ n, fun v => by simp [hq]⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → (α → ℝ) → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly fun v => ∑ i ∈ s, f i v := by
  choose q hq using hf
  exact ⟨∑ i ∈ s, q i, fun v => by simp [hq]⟩

lemma prod {ι : Type*} (s : Finset ι) {f : ι → (α → ℝ) → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly fun v => ∏ i ∈ s, f i v := by
  choose q hq using hf
  exact ⟨∏ i ∈ s, q i, fun v => by simp [hq]⟩

lemma comp {β : Type*} {f : (α → ℝ) → ℝ} (hf : IsPoly f) (σ : α → β) :
    IsPoly fun w : β → ℝ => f (w ∘ σ) := by
  obtain ⟨q, hq⟩ := hf
  refine ⟨FreeCommRing.lift (fun a => FreeCommRing.of (σ a)) q, fun w => ?_⟩
  show f (w ∘ σ) = _
  rw [hq]
  clear hq
  induction q using FreeCommRing.induction_on with
  | neg_one => simp
  | of a => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

end IsPoly

/-- `P` cuts out a subset of `ℝ^α` that is definable without parameters in the language of
rings. -/
def Def (P : (α → ℝ) → Prop) : Prop :=
  (∅ : Set ℝ).Definable Language.ring (Set.ofPred P)

namespace Def

lemma of_iff {P Q : (α → ℝ) → Prop} (h : ∀ v, P v ↔ Q v) (hQ : Def Q) : Def P := by
  have : Set.ofPred P = Set.ofPred Q := Set.ext h
  rw [Def, this]; exact hQ

lemma eq {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : Def fun v => f v = g v := by
  obtain ⟨q, hq⟩ := hf; obtain ⟨r, hr⟩ := hg
  rw [Def, Set.empty_definable_iff]
  refine ⟨Term.equal (termOfFreeCommRing q) (termOfFreeCommRing r), Set.ext fun v => ?_⟩
  simp [hq, hr, Formula.Realize, Term.equal, Set.mem_ofPred_eq]

lemma and {P Q : (α → ℝ) → Prop} (hP : Def P) (hQ : Def Q) : Def fun v => P v ∧ Q v :=
  Set.Definable.inter hP hQ

lemma or {P Q : (α → ℝ) → Prop} (hP : Def P) (hQ : Def Q) : Def fun v => P v ∨ Q v :=
  Set.Definable.union hP hQ

lemma not {P : (α → ℝ) → Prop} (hP : Def P) : Def fun v => ¬P v :=
  Set.Definable.compl hP

lemma imp {P Q : (α → ℝ) → Prop} (hP : Def P) (hQ : Def Q) : Def fun v => P v → Q v :=
  of_iff (fun _ => imp_iff_not_or) (hP.not.or hQ)

/-- Conjunction over a finite index type. -/
lemma forall_fin {ι : Type*} [Finite ι] {P : ι → (α → ℝ) → Prop} (hP : ∀ i, Def (P i)) :
    Def fun v => ∀ i, P i v := by
  have : Set.ofPred (fun v => ∀ i, P i v) = ⋂ i, Set.ofPred (P i) := by ext; simp [Set.mem_ofPred_eq]
  rw [Def, this]; exact Set.definable_iInter_of_finite hP

/-- Universal quantification over a finite block of real variables. -/
lemma forall_vars {β : Type*} [Finite β] {P : (α ⊕ β → ℝ) → Prop} (hP : Def P) :
    Def fun v => ∀ u : β → ℝ, P (Sum.elim v u) :=
  Set.Definable.forall_of_finite hP

/-- Existential quantification over a finite block of real variables. -/
lemma exists_vars {β : Type*} [Finite β] {P : (α ⊕ β → ℝ) → Prop} (hP : Def P) :
    Def fun v => ∃ u : β → ℝ, P (Sum.elim v u) :=
  Set.Definable.exists_of_finite hP

/-- `≤` is definable from the ring operations: `x ≤ y ↔ ∃ z, y = x + z ^ 2`. -/
lemma le {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : Def fun v => f v ≤ g v := by
  refine of_iff (Q := fun v => ∃ u : Unit → ℝ,
      g (Sum.elim v u ∘ Sum.inl) = f (Sum.elim v u ∘ Sum.inl) + Sum.elim v u (Sum.inr ()) ^ 2)
    (fun v => ?_) (exists_vars (eq (hg.comp _) ((hf.comp _).add ((IsPoly.var _).pow 2))))
  simp only [Sum.elim_comp_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun _ => √(g v - f v), by rw [sq_sqrt (by linarith)]; ring⟩
  · rintro ⟨u, hu⟩
    nlinarith [sq_nonneg (u ())]

lemma lt {f g : (α → ℝ) → ℝ} (hf : IsPoly f) (hg : IsPoly g) : Def fun v => f v < g v :=
  of_iff (fun _ => not_le.symm) (le hg hf).not

end Def

end Toolkit

/-! ### Clearing denominators of integer powers -/

lemma zpow_eq_div_pow {x : ℝ} (hx : x ≠ 0) (z : ℤ) : x ^ z = x ^ z.toNat / x ^ (-z).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx]
  congr 1; omega

lemma prod_zpow_eq_div {κ : Type*} (s : Finset κ) (x : κ → ℝ) (hx : ∀ k ∈ s, x k ≠ 0)
    (z : κ → ℤ) :
    ∏ k ∈ s, x k ^ z k = (∏ k ∈ s, x k ^ (z k).toNat) / ∏ k ∈ s, x k ^ (-z k).toNat := by
  rw [← prod_div_distrib]
  exact prod_congr rfl fun k hk => zpow_eq_div_pow (hx k hk) _

lemma div_eq_mul_div_iff {a a' b b' T : ℝ} (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    a / a' = T * (b / b') ↔ a * b' = T * b * a' := by
  rw [div_eq_iff ha', ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hb']

lemma mul_div_le_iff {r r' T β : ℝ} (hr' : 0 < r') : T * (r / r') ≤ β ↔ T * r ≤ β * r' := by
  rw [← mul_div_assoc, div_le_iff₀ hr']

/-! ### The critical-value set -/

section Crit

variable {Ω : Type*} [Fintype Ω]
variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
variable {ι : Type*} [Fintype ι]

/-- The set of `β ∈ ℝ` bounding `T * ∏ᵢ tᵢ ^ dᵢ` over all critical data `(p, T, t)`.
By `valid_iff_mem_critSet`, the inequality `b ≤ ∑ⱼ cⱼ H(Xⱼ)` holds on `feas B d` iff
`exp (-b)` lies in this set. -/
def critSet (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ) : Set ℝ :=
  {β | ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
    ∀ T : ℝ, 0 < T → ∀ t : ι → ℝ, (∀ i, 0 < t i) →
      (∀ i, (t i - 1) * (∑ k, (B i k : ℝ) * p k - d i) = 0) →
      (∀ k, p k ≠ 0 → ∏ j, marg (X j) p (X j k) ^ c j = T * ∏ i, t i ^ B i k) →
      T * ∏ i, t i ^ d i ≤ β}

theorem valid_iff_mem_critSet (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ)
    (b : ℝ) :
    (∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        b ≤ entComb (fun j => (c j : ℝ)) X p) ↔ exp (-b) ∈ critSet c X B d :=
  valid_iff_semialgebraic c X B d b

/-- Coordinates: `inl 0` is `β`; `inr (inl k)` is `p k`; `inr (inr (inl ()))` is `T`;
`inr (inr (inr i))` is `t i`. -/
abbrev Var (Ω ι : Type*) := Fin 1 ⊕ (Ω ⊕ (Unit ⊕ ι))

omit [Fintype Ω] [Fintype J] [∀ j, Fintype (Y j)] [Fintype ι] in
private lemma isPoly_prod_pow {κ : Type*} [Fintype κ] (x : κ → Var Ω ι) (e : κ → ℕ) :
    IsPoly fun w : Var Ω ι → ℝ => ∏ k, w (x k) ^ e k :=
  IsPoly.prod _ fun _ => (IsPoly.var _).pow _

omit [Fintype J] [∀ j, Fintype (Y j)] [Fintype ι] in
private lemma isPoly_marg (X : ∀ j, Ω → Y j) (j : J) (k : Ω) :
    IsPoly fun w : Var Ω ι → ℝ => marg (X j) (fun k' => w (.inr (.inl k'))) (X j k) :=
  IsPoly.sum _ fun _ => IsPoly.var _

omit [∀ j, Fintype (Y j)] [Fintype ι] in
private lemma isPoly_prod_marg (X : ∀ j, Ω → Y j) (k : Ω) (e : J → ℕ) :
    IsPoly fun w : Var Ω ι → ℝ =>
      ∏ j, marg (X j) (fun k' => w (.inr (.inl k'))) (X j k) ^ e j :=
  IsPoly.prod _ fun j => (isPoly_marg X j k).pow _

omit [∀ j, Fintype (Y j)] in
/-- **`critSet` is definable without parameters** in the language of rings over `ℝ`. -/
theorem critSet_definable (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ) :
    (∅ : Set ℝ).Definable₁ Language.ring (critSet c X B d) := by
  classical
  -- shorthand for the coordinates of `w : Var Ω ι → ℝ`
  let β : (Var Ω ι → ℝ) → ℝ := fun w => w (.inl 0)
  let p : (Var Ω ι → ℝ) → Ω → ℝ := fun w k => w (.inr (.inl k))
  let T : (Var Ω ι → ℝ) → ℝ := fun w => w (.inr (.inr (.inl ())))
  let t : (Var Ω ι → ℝ) → ι → ℝ := fun w i => w (.inr (.inr (.inr i)))
  let m : (Var Ω ι → ℝ) → J → Ω → ℝ := fun w j k => marg (X j) (p w) (X j k)
  -- the cleared, polynomial form of the statement inside the quantifiers
  let Q : (Var Ω ι → ℝ) → Prop := fun w =>
    ((∀ k, 0 ≤ p w k) ∧ ∑ k, p w k = 1 ∧ (∀ i, ∑ k, (B i k : ℝ) * p w k ≤ d i) ∧
      0 < T w ∧ (∀ i, 0 < t w i) ∧
      (∀ i, (t w i - 1) * (∑ k, (B i k : ℝ) * p w k - d i) = 0) ∧
      ∀ k, ¬ p w k = 0 →
        (∏ j, m w j k ^ (c j).toNat) * ∏ i, t w i ^ (-B i k).toNat =
          T w * (∏ i, t w i ^ (B i k).toNat) * ∏ j, m w j k ^ (-c j).toNat) →
    T w * ∏ i, t w i ^ (d i).toNat ≤ β w * ∏ i, t w i ^ (-d i).toNat
  have hQ : Def Q := by
    refine Def.imp
      (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ (Def.and ?_ ?_)))))) ?_
    · exact Def.forall_fin fun k => Def.le (IsPoly.zero) (IsPoly.var _)
    · exact Def.eq (IsPoly.sum _ fun _ => IsPoly.var _) (IsPoly.one)
    · exact Def.forall_fin fun i => Def.le
        (IsPoly.sum _ fun k => (IsPoly.intCast (B i k)).mul (IsPoly.var _)) (IsPoly.intCast (d i))
    · exact Def.lt (IsPoly.zero) (IsPoly.var _)
    · exact Def.forall_fin fun i => Def.lt (IsPoly.zero) (IsPoly.var _)
    · exact Def.forall_fin fun i => Def.eq
        (((IsPoly.var _).sub IsPoly.one).mul
          ((IsPoly.sum _ fun k => (IsPoly.intCast (B i k)).mul (IsPoly.var _)).sub
            (IsPoly.intCast (d i))))
        IsPoly.zero
    · exact Def.forall_fin fun k => Def.imp
        (Def.not (Def.eq (IsPoly.var _) (IsPoly.zero)))
        (Def.eq ((isPoly_prod_marg X k _).mul (isPoly_prod_pow _ _))
          (((IsPoly.var _).mul (isPoly_prod_pow _ _)).mul (isPoly_prod_marg X k _)))
    · exact Def.le ((IsPoly.var _).mul (isPoly_prod_pow _ _))
        ((IsPoly.var _).mul (isPoly_prod_pow _ _))
  -- quantify over `p`, `T`, `t`
  have hall := Def.forall_vars (β := Ω ⊕ (Unit ⊕ ι)) hQ
  refine Def.of_iff (fun v => ?_) hall
  simp only [Set.mem_ofPred_eq, critSet, feas, Set.mem_inter_iff, probSimplex,
    Q, β, p, T, t, m, Sum.elim_inl, Sum.elim_inr]
  have hm : ∀ (q : Ω → ℝ), (∀ k, 0 ≤ q k) → ∀ k, q k ≠ 0 → ∀ j, marg (X j) q (X j k) ≠ 0 :=
    fun q hq k hk j =>
      (lt_of_lt_of_le (lt_of_le_of_ne (hq k) (Ne.symm hk)) (le_marg (X j) hq k)).ne'
  have key : ∀ (q : Ω → ℝ), (∀ k, 0 ≤ q k) → ∀ T : ℝ, ∀ t : ι → ℝ, (∀ i, 0 < t i) →
      ∀ k, q k ≠ 0 →
        (∏ j, marg (X j) q (X j k) ^ c j = T * ∏ i, t i ^ B i k ↔
          (∏ j, marg (X j) q (X j k) ^ (c j).toNat) * ∏ i, t i ^ (-B i k).toNat =
            T * (∏ i, t i ^ (B i k).toNat) * ∏ j, marg (X j) q (X j k) ^ (-c j).toNat) := by
    intro q hq T t ht k hk
    rw [prod_zpow_eq_div _ _ (fun j _ => hm q hq k hk j),
      prod_zpow_eq_div _ _ (fun i _ => (ht i).ne'),
      div_eq_mul_div_iff (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hm q hq k hk j))
        (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht i).ne')]
  have concl : ∀ (T β : ℝ) (t : ι → ℝ), (∀ i, 0 < t i) →
      (T * ∏ i, t i ^ d i ≤ β ↔
        T * ∏ i, t i ^ (d i).toNat ≤ β * ∏ i, t i ^ (-d i).toNat) := by
    intro T β t ht
    rw [prod_zpow_eq_div _ _ (fun i _ => (ht i).ne'),
      mul_div_le_iff (prod_pos fun i _ => pow_pos (ht i) _)]
  constructor
  · intro h u ⟨hp0, hp1, hB, hT, ht, hs, hcrit⟩
    rw [← concl _ _ _ ht]
    exact h _ ⟨⟨hp0, hp1⟩, hB⟩ _ hT _ ht hs fun k hk => (key _ hp0 _ _ ht k hk).2 (hcrit k hk)
  · intro h q ⟨⟨hp0, hp1⟩, hB⟩ T hT t ht hs hcrit
    rw [concl _ _ _ ht]
    exact h (Sum.elim q (Sum.elim (fun _ => T) t))
      ⟨hp0, hp1, hB, hT, ht, hs, fun k hk => (key q hp0 T t ht k hk).1 (hcrit k hk)⟩

end Crit

/-! ### Random-variable form -/

section RV

variable {n : ℕ} {𝒳 : Fin n → Type*} [∀ i, Fintype (𝒳 i)] [∀ i, DecidableEq (𝒳 i)]
variable {ι : Type*} [Fintype ι]

/-- **Main theorem, definable form.** For integer coefficients `c` and integer constraints
`B p ≤ d` on the joint pmf of `X₀, …, X_{n-1}`, there is a subset `S ⊆ ℝ`, definable in
`(ℝ, +, ·, -, 0, 1)` by a first-order formula without parameters, such that for every `b`:
`b ≤ ∑_I c_I H(X_I)` on all feasible pmfs iff `exp (-b) ∈ S`. -/
theorem exists_definable_rv (c : Finset (Fin n) → ℤ) (B : ι → (∀ i, 𝒳 i) → ℤ) (d : ι → ℤ) :
    ∃ S : Set ℝ, (∅ : Set ℝ).Definable₁ Language.ring S ∧
      ∀ b : ℝ, (∀ p ∈ feas (fun i ω => (B i ω : ℝ)) (fun i => (d i : ℝ)),
        b ≤ ∑ I, (c I : ℝ) * H p I) ↔ exp (-b) ∈ S :=
  ⟨critSet c (fun I => proj I) B d, critSet_definable _ _ _ _,
    fun b => valid_iff_mem_critSet c (fun I => proj I) B d b⟩

end RV

end EntropyDecidable
