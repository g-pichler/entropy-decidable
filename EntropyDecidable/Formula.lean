module

public import EntropyDecidable.Definable

/-!
# An explicit, computable defining formula

`critSet_definable` proves that `critSet c X B d` is `∅`-definable, but only classically: the
statement `Set.Definable` is an existential `Prop`, and the Mathlib constructions behind it
(`termOfFreeCommRing`, `Formula.iAlls`, `Formula.iInf`) are `noncomputable`.

Here, for concretely indexed data (atoms `Fin N`, constraint rows `Fin r`, entropy terms
`Fin s`), we write down the defining formula `critFormula c X B d : Language.ring.Formula (Fin 1)`
as an ordinary computable definition, built only from `Term.var`, `+`, `*`, `-`, `0`, `1`,
`Term.equal`, `⊓`, `⟹`, `∼`, `BoundedFormula.ex` and `BoundedFormula.alls`, and prove
`mem_critSet_iff_realize`: `β ∈ critSet c X B d ↔ (critFormula c X B d).Realize ![β]`.

The order is encoded in the ring language by `x ≤ y ↔ ∃ z, y = x + z * z`.
-/

open Finset Real FirstOrder FirstOrder.Language FirstOrder.Ring

@[expose] public section

namespace EntropyDecidable

namespace Syntax

/-! ### Syntax builders (all computable) -/

variable {α : Type*}

/-- The numeral `n` as `0 + 1 + ⋯ + 1`. -/
def natT : ℕ → Language.ring.Term α
  | 0 => 0
  | n + 1 => natT n + 1

/-- The integer `z` as a term. -/
def intT : ℤ → Language.ring.Term α
  | Int.ofNat n => natT n
  | Int.negSucc n => -natT (n + 1)

/-- `t ^ n` as an iterated product. -/
def powT (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powT t n * t

/-- `∑ i, f i`, folded left to right over `Fin n`. -/
def sumT {n : ℕ} (f : Fin n → Language.ring.Term α) : Language.ring.Term α :=
  (List.ofFn f).foldr (· + ·) 0

/-- `∏ i, f i`, folded left to right over `Fin n`. -/
def prodT {n : ℕ} (f : Fin n → Language.ring.Term α) : Language.ring.Term α :=
  (List.ofFn f).foldr (· * ·) 1

/-- `⋀ i, φ i` over `Fin n`. -/
def conjF {n : ℕ} (φ : Fin n → Language.ring.Formula α) : Language.ring.Formula α :=
  (List.ofFn φ).foldr (· ⊓ ·) ⊤

/-- `s = t`. -/
def eqF (s t : Language.ring.Term α) : Language.ring.Formula α :=
  Term.equal s t

/-- `s ≤ t`, encoded as `∃ z, t = s + z * z`. -/
def leF (s t : Language.ring.Term α) : Language.ring.Formula α :=
  BoundedFormula.ex (Term.bdEqual (t.relabel Sum.inl)
    (s.relabel Sum.inl + Term.var (Sum.inr 0) * Term.var (Sum.inr 0)))

/-- `s < t`, encoded as `¬ t ≤ s`. -/
def ltF (s t : Language.ring.Term α) : Language.ring.Formula α :=
  (leF t s).not

/-- Universally quantify the variables `Sum.inr _ : Fin n`. Unlike `Formula.iAlls`, this needs
no choice of enumeration. -/
def allsFin {n : ℕ} (φ : Language.ring.Formula (α ⊕ Fin n)) : Language.ring.Formula α :=
  (BoundedFormula.relabel (fun a => a) φ).alls

/-! ### Semantics over `ℝ` -/

attribute [local instance] compatibleRingOfRing

variable {v : α → ℝ}

@[simp] lemma realize_natT (n : ℕ) : (natT n : Language.ring.Term α).realize v = n := by
  induction n with
  | zero => simp [natT]
  | succ n ih => simp [natT, ih]

@[simp] lemma realize_intT (z : ℤ) : (intT z : Language.ring.Term α).realize v = z := by
  cases z with
  | ofNat n => simp [intT]
  | negSucc n => simp [intT, Int.negSucc_eq]

@[simp] lemma realize_powT (t : Language.ring.Term α) (n : ℕ) :
    (powT t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [powT]
  | succ n ih => simp [powT, ih, pow_succ]

private lemma realize_foldr_add (l : List (Language.ring.Term α)) :
    (l.foldr (· + ·) 0).realize v = (l.map (Term.realize v)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma realize_foldr_mul (l : List (Language.ring.Term α)) :
    (l.foldr (· * ·) 1).realize v = (l.map (Term.realize v)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] lemma realize_sumT {n : ℕ} (f : Fin n → Language.ring.Term α) :
    (sumT f).realize v = ∑ i, (f i).realize v := by
  rw [sumT, realize_foldr_add, List.map_ofFn, List.sum_ofFn]; rfl

@[simp] lemma realize_prodT {n : ℕ} (f : Fin n → Language.ring.Term α) :
    (prodT f).realize v = ∏ i, (f i).realize v := by
  rw [prodT, realize_foldr_mul, List.map_ofFn, List.prod_ofFn]; rfl

@[simp] lemma realize_ite_term {P : Prop} [Decidable P] (s t : Language.ring.Term α) :
    (if P then s else t).realize v = if P then s.realize v else t.realize v := by
  split_ifs <;> rfl

private lemma realize_foldr_inf (l : List (Language.ring.Formula α)) :
    (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] lemma realize_conjF {n : ℕ} (φ : Fin n → Language.ring.Formula α) :
    (conjF φ).Realize v ↔ ∀ i, (φ i).Realize v := by
  rw [conjF, realize_foldr_inf]
  simp [List.mem_ofFn]

@[simp] lemma realize_eqF (s t : Language.ring.Term α) :
    (eqF s t).Realize v ↔ s.realize v = t.realize v := by
  simp [eqF, Formula.Realize, Term.equal]

@[simp] lemma realize_leF (s t : Language.ring.Term α) :
    (leF s t).Realize v ↔ s.realize v ≤ t.realize v := by
  simp only [leF, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_relabel, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul,
    Sum.elim_comp_inl, Term.realize_var, Sum.elim_inr]
  refine ⟨fun ⟨z, hz⟩ => ?_, fun h => ⟨√(t.realize v - s.realize v), ?_⟩⟩
  · rw [hz]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · show t.realize v = s.realize v + √(t.realize v - s.realize v) * √(t.realize v - s.realize v)
    rw [mul_self_sqrt (by linarith)]
    ring

@[simp] lemma realize_ltF (s t : Language.ring.Term α) :
    (ltF s t).Realize v ↔ s.realize v < t.realize v := by
  simp [ltF]

@[simp] lemma realize_allsFin {n : ℕ} (φ : Language.ring.Formula (α ⊕ Fin n)) :
    (allsFin φ).Realize v ↔ ∀ xs : Fin n → ℝ, φ.Realize (Sum.elim v xs) := by
  rw [allsFin, BoundedFormula.realize_alls]
  refine forall_congr' fun xs => ?_
  have h1 : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ fun a => a) = Sum.elim v xs := by
    funext a
    rcases a with a | i
    · rfl
    · simp
  rw [BoundedFormula.realize_relabel, h1, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Syntax

open Syntax

attribute [local instance] compatibleRingOfRing

/-! ### Clearing denominators, in plain real arithmetic -/

section Cleared

variable {Ω : Type*} [Fintype Ω]
variable {J : Type*} [Fintype J] {Y : J → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
variable {ι : Type*} [Fintype ι]

/-- The statement inside the quantifiers of `critSet`, with all integer powers made
polynomial. -/
def Cleared (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ)
    (β : ℝ) (q : Ω → ℝ) (T : ℝ) (t : ι → ℝ) : Prop :=
  ((∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ (∀ i, ∑ k, (B i k : ℝ) * q k ≤ d i) ∧
      0 < T ∧ (∀ i, 0 < t i) ∧
      (∀ i, (t i - 1) * (∑ k, (B i k : ℝ) * q k - d i) = 0) ∧
      ∀ k, ¬ q k = 0 →
        (∏ j, marg (X j) q (X j k) ^ (c j).toNat) * ∏ i, t i ^ (-B i k).toNat =
          T * (∏ i, t i ^ (B i k).toNat) * ∏ j, marg (X j) q (X j k) ^ (-c j).toNat) →
    T * ∏ i, t i ^ (d i).toNat ≤ β * ∏ i, t i ^ (-d i).toNat

omit [∀ j, Fintype (Y j)] in
theorem mem_critSet_iff_cleared (c : J → ℤ) (X : ∀ j, Ω → Y j) (B : ι → Ω → ℤ) (d : ι → ℤ)
    (β : ℝ) : β ∈ critSet c X B d ↔ ∀ q T t, Cleared c X B d β q T t := by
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
  have concl : ∀ (T : ℝ) (t : ι → ℝ), (∀ i, 0 < t i) →
      (T * ∏ i, t i ^ d i ≤ β ↔
        T * ∏ i, t i ^ (d i).toNat ≤ β * ∏ i, t i ^ (-d i).toNat) := by
    intro T t ht
    rw [prod_zpow_eq_div _ _ (fun i _ => (ht i).ne'),
      mul_div_le_iff (prod_pos fun i _ => pow_pos (ht i) _)]
  simp only [critSet, feas, probSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Cleared]
  constructor
  · intro h q T t ⟨hp0, hp1, hB, hT, ht, hs, hcrit⟩
    rw [← concl _ _ ht]
    exact h q ⟨⟨hp0, hp1⟩, hB⟩ T hT t ht hs fun k hk => (key q hp0 T t ht k hk).2 (hcrit k hk)
  · intro h q ⟨⟨hp0, hp1⟩, hB⟩ T hT t ht hs hcrit
    rw [concl _ _ ht]
    exact h q T t ⟨hp0, hp1, hB, hT, ht, hs, fun k hk => (key q hp0 T t ht k hk).1 (hcrit k hk)⟩

end Cleared

/-! ### The formula -/

section Formula

variable {N r s : ℕ} {Y : Fin s → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- Free variables of the matrix: `β`, then `p : Fin N`, then `T`, then `t : Fin r`. -/
abbrev FVar (N r : ℕ) := ((Fin 1 ⊕ Fin N) ⊕ Fin 1) ⊕ Fin r

/-- The quantifier-free matrix: `Cleared` written as a formula. -/
def critMatrix (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j) (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) :
    Language.ring.Formula (FVar N r) :=
  let β : Language.ring.Term (FVar N r) := Term.var (.inl (.inl (.inl 0)))
  let p : Fin N → Language.ring.Term (FVar N r) := fun k => Term.var (.inl (.inl (.inr k)))
  let T : Language.ring.Term (FVar N r) := Term.var (.inl (.inr 0))
  let t : Fin r → Language.ring.Term (FVar N r) := fun i => Term.var (.inr i)
  let m : Fin s → Fin N → Language.ring.Term (FVar N r) := fun j k =>
    sumT fun k' => if X j k' = X j k then p k' else 0
  let Bp : Fin r → Language.ring.Term (FVar N r) := fun i => sumT fun k => intT (B i k) * p k
  let hyp : Language.ring.Formula (FVar N r) :=
    conjF (fun k => leF 0 (p k)) ⊓
    (eqF (sumT p) 1 ⊓
    (conjF (fun i => leF (Bp i) (intT (d i))) ⊓
    (ltF 0 T ⊓
    (conjF (fun i => ltF 0 (t i)) ⊓
    (conjF (fun i => eqF ((t i + -1) * (Bp i + -intT (d i))) 0) ⊓
    conjF fun k => (eqF (p k) 0).not.imp
      (eqF ((prodT fun j => powT (m j k) (c j).toNat) * prodT fun i => powT (t i) (-B i k).toNat)
        (T * (prodT fun i => powT (t i) (B i k).toNat) *
          prodT fun j => powT (m j k) (-c j).toNat)))))))
  hyp.imp (leF (T * prodT fun i => powT (t i) (d i).toNat)
    (β * prodT fun i => powT (t i) (-d i).toNat))

/-- **The defining formula** of `critSet c X B d`: one free variable `β`, and universal
quantifiers over `p : Fin N`, `T` and `t : Fin r`. Computable. -/
def critFormula (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j) (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) :
    Language.ring.Formula (Fin 1) :=
  allsFin (allsFin (allsFin (critMatrix c X B d)))

omit [∀ j, Fintype (Y j)] in
private lemma sum_ite_eq_marg (X : ∀ j, Fin N → Y j) (q : Fin N → ℝ) (j : Fin s) (k : Fin N) :
    ∑ k', (if X j k' = X j k then q k' else 0) = marg (X j) q (X j k) := by
  rw [marg, sum_filter]

omit [∀ j, Fintype (Y j)] in
theorem realize_critFormula (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j) (B : Fin r → Fin N → ℤ)
    (d : Fin r → ℤ) (β : ℝ) :
    (critFormula c X B d).Realize (fun _ => β) ↔
      ∀ q T t, Cleared c X B d β q T t := by
  simp only [critFormula, critMatrix, realize_allsFin, Formula.realize_imp, Formula.realize_inf,
    realize_conjF, realize_leF, realize_ltF, realize_eqF, Formula.realize_not, realize_sumT,
    realize_prodT, realize_powT, realize_intT, realize_ite_term, Term.realize_var,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one,
    Sum.elim_inl, Sum.elim_inr, sum_ite_eq_marg, Cleared]
  constructor
  · intro h q T t
    have := h (fun k => q k) (fun _ => T) t
    simpa [sub_eq_add_neg] using this
  · intro h q T t
    simpa [sub_eq_add_neg] using h q (T 0) t

omit [∀ j, Fintype (Y j)] in
/-- **Main theorem.** `critFormula c X B d` defines `critSet c X B d`. -/
theorem mem_critSet_iff_realize (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j) (B : Fin r → Fin N → ℤ)
    (d : Fin r → ℤ) (β : ℝ) :
    β ∈ critSet c X B d ↔ (critFormula c X B d).Realize (fun _ => β) := by
  rw [mem_critSet_iff_cleared, realize_critFormula]

/-- Validity of `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on `feas B d` is the truth in `ℝ` of the explicit formula
`critFormula c X B d` at `exp (-b)`. -/
theorem valid_iff_realize_critFormula (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) (b : ℝ) :
    (∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        b ≤ entComb (fun j => (c j : ℝ)) X p) ↔
      (critFormula c X B d).Realize (fun _ => exp (-b)) := by
  rw [valid_iff_mem_critSet, mem_critSet_iff_realize]

end Formula

/-! ### Size of a formula (to see that it computes) -/

/-- Number of nodes of a bounded formula (terms count as one node). -/
def fsize {L : Language} {α : Type*} : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => fsize φ + fsize ψ + 1
  | _, .all φ => fsize φ + 1

end EntropyDecidable
