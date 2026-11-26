module

public import EntropyDecidable.Formula

/-!
# Decidability, relative to a decision procedure for the real field

Tarski's theorem says that the first-order theory of `(ℝ, +, ·, -, 0, 1)` is decidable: there is
an algorithm deciding, for every sentence `φ` of the language of rings, whether `ℝ ⊨ φ`.
We do not formalise its proof (quantifier elimination / CAD). Instead we package the *output*
of such an algorithm as a hypothesis:

* `RealDecisionProcedure`: a function `decide : Language.ring.Sentence → Bool` with
  `decide φ = true ↔ ℝ ⊨ φ`.

Any (classical) function with this property exists trivially; the content of Tarski's theorem is
that one can be implemented, i.e. is computable. Lean's type theory has no internal predicate
"this function is computable", so that part stays at the meta level: everything defined below
is an ordinary computable `def` (checked by Lean's compiler), so composing it with a computable
`decide` gives a computable decision procedure for information inequalities.

Main results:
* `algSentence`: the sentence expressing validity of `b ≤ ∑ⱼ cⱼ H(Xⱼ)` on `feas B d`, where
  `exp (-b)` is the unique root of an integer polynomial in a rational isolating interval
  (computable).
* `decideAlg D …`: `D.decide (algSentence …)`, and `decideAlg_iff`: it returns `true` iff the
  inequality is valid.
* Special cases: `decideLogRat_iff` (`b = log (num / den)`, in particular linear information
  inequalities `b = 0` and bounds such as `H(X) ≤ log m`) and `decideRatLog_iff`
  (`b = (k/q) log m`, e.g. rational bounds in bits).
-/

open Finset Real FirstOrder FirstOrder.Language FirstOrder.Ring EntropyDecidable.Syntax

@[expose] public section

namespace EntropyDecidable

attribute [local instance] compatibleRingOfRing

/-- **Tarski's theorem, as a hypothesis**: a Boolean-valued decision procedure for the
first-order theory of the real field in the language of rings. -/
structure RealDecisionProcedure where
  /-- The decision procedure. -/
  decide : Language.ring.Sentence → Bool
  /-- It is correct. -/
  decide_iff : ∀ φ : Language.ring.Sentence, decide φ = true ↔ ℝ ⊨ φ

variable {N r s : ℕ} {Y : Fin s → Type*} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-! ### Algebraic constants

If `exp (-b) = γ` is algebraic, `γ` is pinned down inside the sentence as the unique root of an
integer polynomial `P` in a rational isolating interval `(ln/ld, un/ud)`. No transcendence theory
is needed. A polynomial with coefficients `a : Fin (m+1) → ℤ` is written
`sumT fun i => intT (a i) * powT (Term.var 0) i`. This covers `b = (k/q) log m`
(`decideRatLog_iff`), in particular entropy in bits with rational right-hand side. -/

/-- The sentence `∀ β, (P(β) = 0 ∧ ln < ld β ∧ ud β < un) → critFormula(β)`. -/
def algSentence (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j) (B : Fin r → Fin N → ℤ)
    (d : Fin r → ℤ) (P : Language.ring.Term (Fin 1)) (ln ld un ud : ℕ) :
    Language.ring.Sentence :=
  allsFin (α := Empty) (n := 1)
    (((eqF (P.relabel Sum.inr) 0 ⊓ ltF (natT ln) (natT ld * Term.var (Sum.inr 0))) ⊓
        ltF (natT ud * Term.var (Sum.inr 0)) (natT un)).imp
      ((critFormula c X B d).relabel fun _ => Sum.inr 0))

omit [∀ j, Fintype (Y j)] in
theorem realize_algSentence_iff_mem (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) (P : Language.ring.Term (Fin 1)) (ln ld un ud : ℕ)
    {γ : ℝ} (hγ : ∀ β : ℝ,
      (P.realize (fun _ => β) = 0 ∧ (ln : ℝ) < ld * β ∧ ud * β < (un : ℝ)) ↔ β = γ) :
    ℝ ⊨ algSentence c X B d P ln ld un ud ↔ γ ∈ critSet c X B d := by
  rw [Sentence.Realize, algSentence, realize_allsFin]
  simp only [Formula.realize_imp, Formula.realize_inf, realize_eqF, realize_ltF,
    Term.realize_relabel, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_zero,
    realize_natT, Term.realize_var, Sum.elim_inr, Formula.realize_relabel]
  constructor
  · intro h
    have hr := (hγ γ).2 rfl
    have := h (fun _ => γ) ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
    rwa [mem_critSet_iff_realize]
  · intro h xs ⟨⟨h1, h2⟩, h3⟩
    have hx : xs 0 = γ := (hγ (xs 0)).1
      ⟨by convert h1 using 2; funext i; rw [Fin.fin_one_eq_zero i]; rfl, h2, h3⟩
    convert (mem_critSet_iff_realize c X B d _).1 h using 2
    simp [hx]

/-- **Decision procedure, algebraic constant.** -/
def decideAlg (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) (P : Language.ring.Term (Fin 1))
    (ln ld un ud : ℕ) : Bool :=
  D.decide (algSentence c X B d P ln ld un ud)

/-- **Decidability for algebraic `exp (-b)`, relative to Tarski.** If `exp (-b)` is the unique
root of `P` in `(ln/ld, un/ud)`, then `decideAlg D …` returns `true` iff `b ≤ ∑ⱼ cⱼ H(Xⱼ)` holds
for all feasible distributions. -/
theorem decideAlg_iff (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) (P : Language.ring.Term (Fin 1)) (ln ld un ud : ℕ)
    (b : ℝ) (hb : ∀ β : ℝ,
      (P.realize (fun _ => β) = 0 ∧ (ln : ℝ) < ld * β ∧ ud * β < (un : ℝ)) ↔ β = exp (-b)) :
    decideAlg D c X B d P ln ld un ud = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        b ≤ entComb (fun j => (c j : ℝ)) X p := by
  rw [decideAlg, D.decide_iff, realize_algSentence_iff_mem c X B d P ln ld un ud hb,
    valid_iff_mem_critSet]

/-- The polynomial `m^k β^q - 1`, whose unique root in `(0, 2)` is `exp (-(k/q) log m)`. -/
def ratLogPoly (k q m : ℕ) : Language.ring.Term (Fin 1) :=
  natT (m ^ k) * powT (Term.var 0 : Language.ring.Term (Fin 1)) q + -1

lemma ratLogPoly_root {k q m : ℕ} (hq : 0 < q) (hm : 0 < m) (β : ℝ) :
    ((ratLogPoly k q m).realize (fun _ => β) = 0 ∧ ((0 : ℕ) : ℝ) < (1 : ℕ) * β ∧
        ((1 : ℕ) : ℝ) * β < ((2 : ℕ) : ℝ)) ↔ β = exp (-((k / q : ℝ) * log m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hlog : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  simp only [ratLogPoly, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_mul, realize_natT,
    realize_powT, Term.realize_var, FirstOrder.Ring.realize_one, Nat.cast_pow, Nat.cast_zero,
    Nat.cast_one, one_mul, Nat.cast_ofNat, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨h, hpos, -⟩
    have h2 : (q : ℝ) * log β = -(k * log m) := by
      have := congrArg log h
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_one] at this
      linarith
    rw [← exp_log hpos]
    congr 1
    field_simp
    linarith
  · rintro rfl
    refine ⟨?_, exp_pos _, ?_⟩
    · rw [← exp_nat_mul, ← exp_log (pow_pos hm' k), ← exp_add, log_pow]
      convert exp_zero using 2
      field_simp
      ring
    · calc exp (-((k / q : ℝ) * log m)) ≤ 1 :=
            exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        _ < 2 := one_lt_two

/-- **Rational multiples of logarithms**: `(k/q) log m ≤ ∑ⱼ cⱼ H(Xⱼ)`, decided by one call to the
real decision procedure. With `m = 2` this is `k/q ≤ ∑ⱼ cⱼ H(Xⱼ)` measured in bits. -/
theorem decideRatLog_iff (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) {k q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    decideAlg D c X B d (ratLogPoly k q m) 0 1 2 1 = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        (k / q : ℝ) * log m ≤ entComb (fun j => (c j : ℝ)) X p :=
  decideAlg_iff D c X B d _ 0 1 2 1 _ (ratLogPoly_root hq hm)

/-- The polynomial `num β - den`, whose unique root in `(0, (den + 1) / num)` is `den / num`. -/
def logRatPoly (num den : ℕ) : Language.ring.Term (Fin 1) :=
  natT num * (Term.var 0 : Language.ring.Term (Fin 1)) + -natT den

lemma logRatPoly_root {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) (β : ℝ) :
    ((logRatPoly num den).realize (fun _ => β) = 0 ∧ ((0 : ℕ) : ℝ) < (1 : ℕ) * β ∧
        (num : ℝ) * β < ((den + 1 : ℕ) : ℝ)) ↔ β = exp (-log (num / den)) := by
  have hn : (0 : ℝ) < num := by exact_mod_cast hnum
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  rw [exp_neg, exp_log (div_pos hn hd), inv_div]
  simp only [logRatPoly, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg,
    FirstOrder.Ring.realize_mul, realize_natT, Term.realize_var, Nat.cast_zero, Nat.cast_one,
    one_mul, Nat.cast_add, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨h, -, -⟩
    field_simp
    linarith
  · rintro rfl
    refine ⟨by field_simp, by positivity, ?_⟩
    field_simp
    linarith

/-- **Rational logarithms**: `log (num / den) ≤ ∑ⱼ cⱼ H(Xⱼ)`, decided by one call to the real
decision procedure. With `num = den = 1` this is a linear information inequality `0 ≤ ∑ⱼ cⱼ H(Xⱼ)`;
with `num = 1`, `den = m` and `c = -1` it is `H(X) ≤ log m`. -/
theorem decideLogRat_iff (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    decideAlg D c X B d (logRatPoly num den) 0 1 (den + 1) num = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        log (num / den) ≤ entComb (fun j => (c j : ℝ)) X p :=
  decideAlg_iff D c X B d _ 0 1 (den + 1) num _ (logRatPoly_root hnum hden)

/-- Linear information inequalities (`b = 0`). -/
theorem decideLinear_iff (D : RealDecisionProcedure) (c : Fin s → ℤ) (X : ∀ j, Fin N → Y j)
    (B : Fin r → Fin N → ℤ) (d : Fin r → ℤ) :
    decideAlg D c X B d (logRatPoly 1 1) 0 1 2 1 = true ↔
      ∀ p ∈ feas (fun i k => (B i k : ℝ)) (fun i => (d i : ℝ)),
        0 ≤ entComb (fun j => (c j : ℝ)) X p := by
  simpa using decideLogRat_iff D c X B d one_pos one_pos

end EntropyDecidable
