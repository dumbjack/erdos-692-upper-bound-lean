/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Finset BigOperators
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos692

/--
The set of integers with exactly one divisor in the open interval $(n, m)$.
-/
def exactlyOneDivisorIn (n m : ℕ) : Set ℕ :=
  {x | {d ∈ Set.Ioo n m | d ∣ x}.ncard = 1}

/--
$\delta_1(n,m)$ is the density of the set of integers with exactly one divisor in $(n,m)$.
-/
def IsDelta₁ (n m : ℕ) (δ : ℝ) : Prop :=
  (exactlyOneDivisorIn n m).HasDensity δ

end Erdos692

namespace Erdos692Proof

/-! ### Section 1: Elementary Chebyshev and Mertens bounds -/

/-- Prime product over `[1, n]`: `∏_{p ≤ n} p ≤ 4 ^ n` via central binomials. -/
private lemma prod_primes_Icc_le_four_pow : ∀ n : ℕ,
    (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> decide
    · push Not at hn
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hsub : (Finset.Icc 1 (m + m)).filter Nat.Prime =
            (Finset.Icc 1 (m + m - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have hpeq : p = m + m := by omega
            subst hpeq
            have h2dvd : 2 ∣ m + m := ⟨m, by ring⟩
            rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h21 | h2m <;> omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        calc ∏ p ∈ (Finset.Icc 1 (m + m - 1)).filter Nat.Prime, p
            ≤ 4 ^ (m + m - 1) := ih (m + m - 1) (by omega)
          _ ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · left; exact ⟨⟨h1, hle⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have h2 : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤
            Nat.choose (2 * m + 1) m := by
          have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
              Nat.choose (2 * m + 1) m := by
            apply Finset.prod_primes_dvd
            · intro p hp; exact Nat.prime_iff.mp (Finset.mem_filter.mp hp).2
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
              have hchoose := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
              have hpdvd_num : p ∣ (2 * m + 1).factorial := hp.2.dvd_factorial.mpr hp.1.2
              rw [← hchoose] at hpdvd_num
              have hnot1 : ¬ p ∣ m.factorial := fun h => by
                have := hp.2.dvd_factorial.mp h; omega
              have hnot2 : ¬ p ∣ (2 * m + 1 - m).factorial := fun h => by
                have := hp.2.dvd_factorial.mp h; omega
              rcases hp.2.dvd_mul.mp hpdvd_num with h12 | h3
              · rcases hp.2.dvd_mul.mp h12 with h1' | h2'
                · exact h1'
                · exact absurd h2' hnot1
              · exact absurd h3 hnot2
          exact Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
              ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
            have h12 : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
              omega
            have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) h12
            rw [Finset.sum_pair (by omega)] at hle
            exact hle
          rw [Nat.sum_range_choose] at hsum
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
            congr 1; omega
          rw [hsym] at hsum
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            calc 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
              _ = 2 * (2 ^ 2) ^ m := by rw [pow_mul]
              _ = 2 * 4 ^ m := by norm_num
          omega
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 (h2.trans hchoose_le)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

/-- Chebyshev's θ upper bound: `∑_{p ≤ n} log p ≤ (log 4) * n`. -/
private lemma theta_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hlog : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact ne_of_gt (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
  rw [hlog]
  have hcast : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primes_Icc_le_four_pow n
  calc Real.log (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hcast
    _ = n * Real.log 4 := Real.log_pow 4 n
    _ = Real.log 4 * n := by ring

/-- Chebyshev's ψ upper bound: `∑_{p ≤ n} ⌊log_p n⌋ * log p ≤ 4 * n`. -/
private lemma psi_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((Nat.log p n : ℕ) : ℝ) * Real.log p ≤ 4 * n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hsplit : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((Nat.log p n : ℕ) : ℝ) * Real.log p =
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p) +
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (((Nat.log p n : ℕ) : ℝ) - 1) * Real.log p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _; ring
  rw [hsplit]
  have h1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := theta_le n
  have h2 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (((Nat.log p n : ℕ) : ℝ) - 1) * Real.log p ≤
      2 * n := by
    have hsub : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (((Nat.log p n : ℕ) : ℝ) - 1) * Real.log p ≤
        if p * p ≤ n then Real.log n else 0 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hlogp_pos : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.1)
      by_cases hpp : p * p ≤ n
      · simp only [hpp, ↓reduceIte]
        have hpow : (p : ℝ) ^ (Nat.log p n) ≤ n := by
          exact_mod_cast Nat.pow_log_le_self p hn
        have hlogpow : ((Nat.log p n : ℕ) : ℝ) * Real.log p ≤ Real.log n := by
          rw [← Real.log_pow]
          exact Real.log_le_log (pow_pos (by exact_mod_cast hp.2.pos) _) hpow
        nlinarith
      · simp only [hpp, ↓reduceIte]
        have hlog1 : Nat.log p n ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hpow : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.2.pos hgt).trans
            (Nat.pow_log_le_self p hn)
          rw [sq] at hpow
          exact hpp hpow
        have hcast : ((Nat.log p n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hlog1
        nlinarith
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (((Nat.log p n : ℕ) : ℝ) - 1) * Real.log p
        ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (if p * p ≤ n then Real.log n else 0) :=
          Finset.sum_le_sum hsub
      _ ≤ ∑ p ∈ Finset.Icc 1 (Nat.sqrt n), Real.log n := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨hp.1.1.1, Nat.le_sqrt.mpr hp.2⟩
          · intro _ _ _; exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      _ = (Nat.sqrt n : ℝ) * Real.log n := by
          rw [Finset.sum_const, Nat.card_Icc, show Nat.sqrt n + 1 - 1 = Nat.sqrt n by omega,
            nsmul_eq_mul]
      _ ≤ 2 * n := by
          have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le n
          have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
            have hpos : (0 : ℝ) < Real.sqrt n :=
              Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
            have h1' : Real.log (Real.sqrt n) ≤ Real.sqrt n := by
              linarith [Real.log_le_sub_one_of_pos hpos]
            have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
              rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring
            linarith
          have hmul : (Nat.sqrt n : ℝ) * Real.log n ≤ Real.sqrt n * (2 * Real.sqrt n) :=
            mul_le_mul hsqrt hlog_le
              (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
              (Real.sqrt_nonneg _)
          have hsq : Real.sqrt n * (2 * Real.sqrt n) = 2 * n := by
            have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
            linarith
          linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2' : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    push_cast; linarith
  nlinarith

/-- Lower bound for `log (n!)`: `n * log n - n ≤ log (n!)` for `n ≥ 1`. -/
private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hdiv_pos : (0 : ℝ) < (n : ℝ) ^ n / (n.factorial : ℝ) := div_pos (pow_pos hpos n) hfac_pos
  have hlog := Real.log_le_log hdiv_pos hexp
  rw [Real.log_div (ne_of_gt (pow_pos hpos n)) (ne_of_gt hfac_pos),
    Real.log_pow, Real.log_exp] at hlog
  linarith

/-- Upper bound for `log (n!)`: `log (n!) ≤ n * log n` for `n ≥ 1`. -/
private lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hle
    _ = n * Real.log n := Real.log_pow n n

/-- Legendre's formula in log form using `Nat.factorization`. -/
private lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hfac_ne
    have h' : (n.factorial : ℝ) =
        ((∏ p ∈ n.factorial.factorization.support, p ^ n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [h', Nat.support_factorization, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _; push_cast; rfl
  rw [hprod, Real.log_prod]
  · have hsub : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact ⟨⟨hp.pos, hp.dvd_factorial.mp hdvd⟩, hp⟩
      · rintro ⟨⟨_, hpn⟩, hp⟩
        exact ⟨hp, hp.dvd_factorial.mpr hpn, hfac_ne⟩
    rw [hsub]
    apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ne_of_gt (pow_pos (Nat.cast_pos.mpr hp'.pos) _)

/-- Elementary bound `∑_{2 ≤ k ≤ n} (log k) / (k * (k - 1)) ≤ 8`. -/
private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hsk : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk0
    have hsk1 : (0 : ℝ) < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1
    have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt k := by
      have h1 : Real.log (Real.sqrt k) ≤ Real.sqrt k := by
        linarith [Real.log_le_sub_one_of_pos hsk]
      have hsq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt k) := by
        rw [Real.log_sqrt (le_of_lt hk0)]; ring
      linarith
    have hdiff : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
        1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt k * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1))) := by
      have hsum_pos : (0 : ℝ) < Real.sqrt k + Real.sqrt ((k : ℝ) - 1) := by positivity
      have hsqdiff : (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) = 1 := by
        have h1 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (le_of_lt hk0)
        have h2 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) - 1) = (k : ℝ) - 1 :=
          Real.mul_self_sqrt (le_of_lt hk1)
        nlinarith
      field_simp
      linarith
    rw [hdiff]
    have hle_den : Real.sqrt ((k : ℝ) - 1) * Real.sqrt k * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) ≤
        2 * (k : ℝ) * Real.sqrt k := by
      have h1 : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (le_of_lt hk0)
      have h3 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt k ≤ k := by
        calc Real.sqrt ((k : ℝ) - 1) * Real.sqrt k
            ≤ Real.sqrt k * Real.sqrt k := mul_le_mul_of_nonneg_right h1 (le_of_lt hsk)
          _ = k := h2
      have h4 : Real.sqrt k + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt k := by linarith
      calc Real.sqrt ((k : ℝ) - 1) * Real.sqrt k * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1))
          ≤ k * (2 * Real.sqrt k) := mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = 2 * (k : ℝ) * Real.sqrt k := by ring
    have hden_pos : (0 : ℝ) < Real.sqrt ((k : ℝ) - 1) * Real.sqrt k *
        (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) := by positivity
    have h1 : 1 / (2 * (k : ℝ) * Real.sqrt k) ≤
        1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt k * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1))) :=
      one_div_le_one_div_of_le hden_pos hle_den
    have h2 : Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 4 / ((k : ℝ) * Real.sqrt k) := by
      have hkm1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
      have hksq : (k : ℝ) * Real.sqrt k * Real.sqrt k = (k : ℝ) * (k : ℝ) := by
        have : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (le_of_lt hk0)
        nlinarith
      rw [div_le_div_iff₀ (mul_pos hk0 hk1) (mul_pos hk0 hsk)]
      nlinarith
    have h3 : 4 / ((k : ℝ) * Real.sqrt k) = 8 * (1 / (2 * (k : ℝ) * Real.sqrt k)) := by ring
    linarith
  calc ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        by_cases hn2 : n < 2
        · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; norm_num
        · push Not at hn2
          have htele : ∀ m : ℕ, 2 ≤ m →
              ∑ k ∈ Finset.Icc 2 m,
                (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt (m : ℝ) := by
            intro m hm2
            induction m with
            | zero => omega
            | succ r ih =>
              by_cases hr : r < 2
              · have hr1 : r = 1 := by omega
                subst hr1
                simp [Finset.Icc_self]
                norm_num
              · push Not at hr
                rw [Finset.sum_Icc_succ_top (by omega), ih hr]
                have hcast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
                rw [hcast]
                ring
          rw [htele n hn2, Real.sqrt_one, div_one]
          have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
          linarith
    _ = 8 := by ring

/-- Mertens' first theorem (elementary): `|∑_{p ≤ n} (log p) / p - log n| ≤ 12` for `n ≥ 1`. -/
private lemma mertens_first (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p - Real.log n| ≤ 12 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hleg := log_factorial_eq_sum_primes n
  have hval_lower : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp'⟩
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    rw [Nat.factorization_def _ hp', multiplicity_factorial hlt]
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
      simp only [Finset.mem_Ico]
      exact ⟨le_rfl, Nat.lt_succ_of_le
        (Nat.log_pos hp'.one_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)⟩
    have hle : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simpa using (Nat.cast_le (α := ℝ)).mpr hle
  have hval_upper : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1)) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp'⟩
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    rw [Nat.factorization_def _ hp', multiplicity_factorial hlt, Nat.cast_sum]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hterm : ∀ i ∈ Finset.Ico 1 (Nat.log p n + 1),
        ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ i := by
      intro i _
      rw [le_div_iff₀ (pow_pos hp0 i)]
      exact_mod_cast Nat.div_mul_le_self n (p ^ i)
    have hsum_le : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by
      apply Finset.sum_le_sum
      intro i hi
      calc ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ i := hterm i hi
        _ = (n : ℝ) * (1 / (p : ℝ)) ^ i := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hgeom : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / (p : ℝ)) ^ i ≤ 1 / ((p : ℝ) - 1) := by
      have hshift : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / (p : ℝ)) ^ i =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range (Nat.log p n), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
        · intro i hi; simp only [Finset.mem_Ico] at hi
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
          ring
      rw [hshift, geom_sum_eq (ne_of_lt (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1))]
      have hnonneg : 0 ≤ (1 / (p : ℝ)) ^ (Nat.log p n) := by positivity
      have hden : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1
        linarith
      have hle1 : ((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
        rw [show ((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ Nat.log p n) / (1 - 1 / (p : ℝ)) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring]
        apply div_le_div_of_nonneg_right _ (le_of_lt hden)
        linarith
      calc (1 / (p : ℝ)) * (((1 / (p : ℝ)) ^ Nat.log p n - 1) / (1 / (p : ℝ) - 1))
          ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 1 / ((p : ℝ) - 1) := by field_simp
    have heq : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1)) := by
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0' : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    calc ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)
        ≤ (n : ℝ) * ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 / (p : ℝ)) ^ i := by
          rw [Finset.mul_sum]; exact hsum_le
      _ ≤ (n : ℝ) * (1 / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
      _ = (n : ℝ) / ((p : ℝ) - 1) := by ring
      _ = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1)) := heq
  have htail : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * (p - 1)) ≤ 8 := by
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * (p - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨hp.2.two_le, hp.1.2⟩
          · intro k hk _
            simp only [Finset.mem_Icc] at hk
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            have hk2 : (0 : ℝ) < (k : ℝ) - 1 := by
              have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
              linarith
            exact div_nonneg (Real.log_nonneg hk1) (by positivity)
      _ ≤ 8 := sum_log_div_mul_pred_le n
  -- Upper bound on ∑ (log p) / p:
  have hupper : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p ≤ Real.log n + 2 := by
    have h1 : (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p -
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p ≤ Real.log (n.factorial : ℝ) := by
      rw [hleg, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
      have hdiv_ge : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hp'.pos
        have hlt' : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) + 1) := by exact_mod_cast hlt
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp'.pos
        rw [sub_le_iff_le_add, div_le_iff₀ hp0]
        linarith
      have hlow := hval_lower p hp
      have : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (hdiv_ge.trans hlow) hlogp
    have hth : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p ≤ 2 * n := by
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have h2' : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        push_cast; linarith
      nlinarith [theta_le n]
    have hfac := log_factorial_le n
    have hmul : (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p ≤
        (n : ℝ) * (Real.log n + 2) := by linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  -- Lower bound on ∑ (log p) / p:
  have hlower : Real.log n - 9 ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p := by
    have h1 : Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p +
        (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * (p - 1)) := by
      rw [hleg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
      have hup := hval_upper p hp
      calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p
          ≤ ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1))) * Real.log p :=
            mul_le_mul_of_nonneg_right hup hlogp
        _ = (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * (p - 1))) := by ring
    have hfac := log_factorial_ge n hn
    have hmul : (n : ℝ) * (Real.log n - 9) ≤
        (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos
  rw [abs_le]
  constructor <;> linarith

/-- Mertens' second theorem (elementary): `|∑_{p ≤ n} 1/p - log (log n)| ≤ 40` for `n ≥ 3`. -/
private lemma mertens_second (n : ℕ) (hn : 3 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p - Real.log (Real.log n)| ≤ 40 := by
  let M : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log p / p
  have hMdiff : ∀ k : ℕ, 2 ≤ k →
      M k - M (k - 1) = if Nat.Prime k then Real.log k / k else 0 := by
    intro k hk
    dsimp only [M]
    have hsplit : (Finset.Icc 1 k).filter Nat.Prime =
        (Finset.Icc 1 (k - 1)).filter Nat.Prime ∪
        if Nat.Prime k then {k} else ∅ := by
      ext p
      by_cases hpk : Nat.Prime k
      · simp only [hpk, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpeq : p = k
          · right; exact hpeq
          · left; exact ⟨⟨h1, by omega⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, le_rfl⟩, hpk⟩
      · simp only [hpk, ↓reduceIte, Finset.union_empty, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          refine ⟨⟨h1, ?_⟩, hp⟩
          by_contra hlt
          have : p = k := by omega
          subst this; exact hpk hp
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨h1, by omega⟩, hp⟩
    rw [hsplit]
    by_cases hpk : Nat.Prime k
    · simp only [hpk, ↓reduceIte]
      have hdisj : Disjoint ((Finset.Icc 1 (k - 1)).filter Nat.Prime) {k} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_union hdisj, Finset.sum_singleton]
      ring
    · simp only [hpk, ↓reduceIte, Finset.union_empty]
      ring
  -- Abel summation identity
  have habel : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p =
      M n / Real.log n +
      ∑ k ∈ Finset.Icc 2 (n - 1), M k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    have hlhs : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p =
        ∑ k ∈ Finset.Icc 2 n, (M k - M (k - 1)) / Real.log k := by
      have h1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p =
          ∑ k ∈ Finset.Icc 2 n, if Nat.Prime k then (1 : ℝ) / k else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
      rw [h1]
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [hMdiff k hk2]
      by_cases hpk : Nat.Prime k
      · simp only [hpk, ↓reduceIte]
        have hlogk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
        field_simp
      · simp only [hpk, ↓reduceIte, zero_div]
    rw [hlhs]
    have hM1 : M 1 = 0 := by
      dsimp only [M]
      have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
      rw [this, Finset.sum_empty]
    clear hlhs hMdiff
    have hgen : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (M k - M (k - 1)) / Real.log k =
        M m / Real.log m +
        ∑ k ∈ Finset.Icc 2 (m - 1), M k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r < 2
        · have hr1 : r = 1 := by omega
          subst hr1
          simp [Finset.Icc_self, hM1]
        · push Not at hr
          rw [Finset.sum_Icc_succ_top (by omega), ih hr]
          have hsub : r + 1 - 1 = r := by omega
          rw [hsub]
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr_eq, Finset.sum_Icc_succ_top (by omega)]
          rw [← hr_eq]
          ring
    exact hgen n (by omega)
  rw [habel]
  -- Bound boundary term |M n / log n - 1| ≤ 12
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hbd : |M n / Real.log n - 1| ≤ 12 := by
    have h1 := mertens_first n (by omega)
    rw [show M n / Real.log n - 1 = (M n - Real.log n) / Real.log n by field_simp]
    rw [abs_div, abs_of_pos hlogn_pos, div_le_iff₀ hlogn_pos]
    nlinarith
  -- Split the sum into main part ∑ log k * (1/log k - 1/log(k+1)) and error part
  have hsum_split :
      ∑ k ∈ Finset.Icc 2 (n - 1), M k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      (∑ k ∈ Finset.Icc 2 (n - 1), Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) +
      (∑ k ∈ Finset.Icc 2 (n - 1), (M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hsum_split]
  -- Telescoping helper: ∑_{k ∈ Icc a b} (1 / log k - 1 / log (k + 1)) ≤ 1 / log a
  have htele_invlog : ∀ a b : ℕ, 2 ≤ a →
      ∑ k ∈ Finset.Icc a b, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      1 / Real.log (a : ℝ) := by
    intro a b ha
    by_cases hab : b < a
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
      positivity
    · push Not at hab
      have htele : ∑ k ∈ Finset.Icc a b, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 / Real.log (a : ℝ) - 1 / Real.log ((b + 1 : ℕ) : ℝ) := by
        induction b with
        | zero => omega
        | succ r ih =>
          by_cases hra : r < a
          · have : r + 1 = a := by omega
            rw [this, Finset.Icc_self, Finset.sum_singleton]
          · push Not at hra
            rw [Finset.sum_Icc_succ_top (by omega), ih hra]
            ring
      rw [htele]
      have : 0 < Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b + 1 by omega))
      have : 0 ≤ 1 / Real.log ((b + 1 : ℕ) : ℝ) := by positivity
      linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  -- Error sum bound: ≤ 12 / log 2 ≤ 24
  have herr : |∑ k ∈ Finset.Icc 2 (n - 1),
      (M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| ≤ 24 := by
    calc |∑ k ∈ Finset.Icc 2 (n - 1),
            (M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))|
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            |(M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            12 * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hposk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
          have hle_log : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
          have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
            have := one_div_le_one_div_of_le hposk hle_log
            linarith
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (mertens_first k (by omega)) hdiff_nn
      _ = 12 * ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 12 * (1 / Real.log (2 : ℝ)) := by
          have h1 := htele_invlog 2 (n - 1) le_rfl
          have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [h2] at h1
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 24 := by
          have h1 : 1 / Real.log 2 ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          linarith
  -- Main sum comparison with log (log n)
  have hmain : |∑ k ∈ Finset.Icc 2 (n - 1),
      Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) - Real.log (Real.log n)| ≤ 3 := by
    have htele_ll : ∑ k ∈ Finset.Icc 2 (n - 1),
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      have hgen : ∀ m : ℕ, 2 ≤ m →
          ∑ k ∈ Finset.Icc 2 m,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
          Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr : r < 2
          · have : r = 1 := by omega
            subst this; simp [Finset.Icc_self]; norm_num
          · push Not at hr
            rw [Finset.sum_Icc_succ_top (by omega), ih hr]
            ring
      have h := hgen (n - 1) (by omega)
      have h1 : n - 1 + 1 = n := by omega
      rw [h1] at h
      exact h
    -- For each k ≥ 2, let a = log k, b = log(k+1). Then:
    -- 0 ≤ log(b/a) - a*(1/a - 1/b) ≤ (b - a) * (1/a - 1/b) ≤ 1/a - 1/b.
    have hterm_cmp : ∀ k ∈ Finset.Icc 2 (n - 1),
        0 ≤ (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
            Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ∧
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
            Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
            1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      set a := Real.log (k : ℝ)
      set b := Real.log ((k + 1 : ℕ) : ℝ)
      have ha : 0 < a := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hb : 0 < b := Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
      have hab : a ≤ b := Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      have hba_le : b - a ≤ 1 := by
        have hdiv : b - a = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          rw [Real.log_div (by positivity) (by positivity)]
        rw [hdiv]
        have h1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 ≤ 1 := by
          push_cast
          have hk0 : (0 : ℝ) < k := by positivity
          rw [sub_le_iff_le_add, div_le_iff₀ hk0]
          have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          linarith
        linarith
      have hlog_div : Real.log b - Real.log a = Real.log (b / a) :=
        (Real.log_div (ne_of_gt hb) (ne_of_gt ha)).symm
      have hlower_log : 1 - a / b ≤ Real.log (b / a) := by
        have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h
        rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
        linarith
      have hupper_log : Real.log (b / a) ≤ b / a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hb ha)
      have hsimp : a * (1 / a - 1 / b) = 1 - a / b := by field_simp
      have hdiff_id : (b / a - 1) - (1 - a / b) = (b - a) * (1 / a - 1 / b) := by
        field_simp
      have hdiff_nn : 0 ≤ 1 / a - 1 / b := by
        have := one_div_le_one_div_of_le ha hab; linarith
      rw [hlog_div, hsimp]
      constructor
      · linarith
      · calc Real.log (b / a) - (1 - a / b)
            ≤ (b / a - 1) - (1 - a / b) := by linarith
          _ = (b - a) * (1 / a - 1 / b) := hdiff_id
          _ ≤ 1 * (1 / a - 1 / b) := mul_le_mul_of_nonneg_right hba_le hdiff_nn
          _ = 1 / a - 1 / b := one_mul _
    have hdiff_nn : 0 ≤ (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ))) -
        ∑ k ∈ Finset.Icc 2 (n - 1), Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
      rw [← htele_ll, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg (fun k hk => (hterm_cmp k hk).1)
    have hdiff_le : (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ))) -
        ∑ k ∈ Finset.Icc 2 (n - 1), Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤ 2 := by
      rw [← htele_ll, ← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.Icc 2 (n - 1),
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
              Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun k hk => (hterm_cmp k hk).2)
        _ ≤ 1 / Real.log (2 : ℝ) := by
            have h1 := htele_invlog 2 (n - 1) le_rfl
            have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [h2] at h1
            exact h1
        _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hll2_le : |Real.log (Real.log (2 : ℝ))| ≤ 1 := by
      have hlt1 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hpos2 : 0 < Real.log (2 : ℝ) := by linarith
      have hneg : Real.log (Real.log (2 : ℝ)) ≤ 0 := Real.log_nonpos (le_of_lt hpos2) hlt1
      have hge : -1 ≤ Real.log (Real.log (2 : ℝ)) := by
        have h1 : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact one_div_le_one_div_of_le (by norm_num) he2
        calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
          _ ≤ Real.log (1 / 2) := Real.log_le_log (Real.exp_pos _) h1
          _ ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) hlog2_ge
      rw [abs_le]; constructor <;> linarith
    rw [abs_le] at hll2_le ⊢
    constructor <;> linarith
  -- Combine |bd|, |main|, |err|
  have hcomb : (M n / Real.log n +
      (∑ k ∈ Finset.Icc 2 (n - 1), Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) +
       ∑ k ∈ Finset.Icc 2 (n - 1), (M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)))) -
      Real.log (Real.log n) =
      (M n / Real.log n - 1) + 1 +
      (∑ k ∈ Finset.Icc 2 (n - 1), Real.log k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) -
        Real.log (Real.log n)) +
      ∑ k ∈ Finset.Icc 2 (n - 1), (M k - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    ring
  rw [hcomb]
  rw [abs_le] at hbd hmain herr ⊢
  constructor <;> linarith

/-! ### Section 2: Inclusion-exclusion product weights and density upper bounds -/

/-- For a finite set `P` of primes, `∏ p ∈ P, (1 + t * [p ∣ y])` summed over `y ∈ [1, Y]`
is within `(1 + |t|)^|P|` of `Y * ∏ p ∈ P, (1 + t / p)`. -/
private lemma sum_prod_one_add_dvd_approx (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (t : ℝ) (Y : ℕ) :
    |∑ y ∈ Finset.Icc 1 Y, (∏ p ∈ P, (1 + t * if p ∣ y then (1 : ℝ) else 0)) -
      (Y : ℝ) * ∏ p ∈ P, (1 + t / (p : ℝ))| ≤ (1 + |t|) ^ P.card := by
  have hexp_y : ∀ y : ℕ,
      ∏ p ∈ P, (1 + t * if p ∣ y then (1 : ℝ) else 0) =
      ∑ S ∈ P.powerset, t ^ S.card * if (∏ p ∈ S, p) ∣ y then (1 : ℝ) else 0 := by
    intro y
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases hdvd : (∏ p ∈ S, p) ∣ y
    · simp only [hdvd, ↓reduceIte]
      apply Finset.prod_eq_one
      intro p hp
      have hpy : p ∣ y := dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
      simp only [hpy, ↓reduceIte]
    · simp only [hdvd, ↓reduceIte]
      have hex : ∃ p ∈ S, ¬ p ∣ y := by
        by_contra hall
        push Not at hall
        apply hdvd
        exact Finset.prod_primes_dvd y (fun p hp => Nat.prime_iff.mp (hP p (hSP hp))) hall
      rcases hex with ⟨p, hpS, hndvd⟩
      apply Finset.prod_eq_zero hpS
      simp only [hndvd, ↓reduceIte]
  have hexp_main : ∏ p ∈ P, (1 + t / (p : ℝ)) =
      ∑ S ∈ P.powerset, t ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  have hcount : ∀ D : ℕ, 0 < D →
      ∑ y ∈ Finset.Icc 1 Y, (if D ∣ y then (1 : ℝ) else 0) = ((Y / D : ℕ) : ℝ) := by
    intro D hD
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hbij : ((Finset.Icc 1 Y).filter (D ∣ ·)).card = (Finset.Icc 1 (Y / D)).card := by
      refine Finset.card_bij (fun y _ => y / D) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
        rcases hy.2 with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hy
          · exact hkpos
        rw [Nat.mul_div_cancel_left k hD]
        exact ⟨hk1, (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hy.1.2)⟩
      · intro y1 hy1 y2 hy2 h
        simp only [Finset.mem_filter] at hy1 hy2
        rw [← Nat.mul_div_cancel' hy1.2, ← Nat.mul_div_cancel' hy2.2, h]
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨D * k, ?_, Nat.mul_div_cancel_left k hD⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hD hk.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD).mp hk.2⟩,
          dvd_mul_right D k⟩
    rw [hbij, Nat.card_Icc]
    have : Y / D + 1 - 1 = Y / D := Nat.add_sub_cancel (Y / D) 1
    rw [this]
  simp_rw [hexp_y]
  rw [Finset.sum_comm, hexp_main, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hbound :
      |∑ S ∈ P.powerset,
        ((∑ y ∈ Finset.Icc 1 Y, t ^ S.card * if (∏ p ∈ S, p) ∣ y then (1 : ℝ) else 0) -
          (Y : ℝ) * (t ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)))| ≤
      ∑ S ∈ P.powerset, |t| ^ S.card := by
    calc |∑ S ∈ P.powerset, _|
        ≤ ∑ S ∈ P.powerset,
            |(∑ y ∈ Finset.Icc 1 Y, t ^ S.card * if (∏ p ∈ S, p) ∣ y then (1 : ℝ) else 0) -
              (Y : ℝ) * (t ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ P.powerset, |t| ^ S.card := by
          apply Finset.sum_le_sum
          intro S hS
          have hSP : S ⊆ P := Finset.mem_powerset.mp hS
          have hDpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hP p (hSP hp)).pos)
          rw [← Finset.mul_sum, hcount _ hDpos]
          have hfact : t ^ S.card * ((Y / ∏ p ∈ S, p : ℕ) : ℝ) -
              (Y : ℝ) * (t ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) =
              t ^ S.card * (((Y / ∏ p ∈ S, p : ℕ) : ℝ) - (Y : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
            ring
          rw [hfact, abs_mul, abs_pow]
          have hfrac : |((Y / ∏ p ∈ S, p : ℕ) : ℝ) - (Y : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)| ≤ 1 := by
            set D := ∏ p ∈ S, p
            have hDpos' : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
            have hle : ((Y / D : ℕ) : ℝ) ≤ (Y : ℝ) / D := by
              rw [le_div_iff₀ hDpos']
              exact_mod_cast Nat.div_mul_le_self Y D
            have hge : (Y : ℝ) / D - 1 ≤ ((Y / D : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hDpos']
              have hlt : Y < D * (Y / D + 1) := Nat.lt_mul_div_succ Y hDpos
              have hlt' : (Y : ℝ) < (D : ℝ) * ((Y / D : ℕ) + 1) := by exact_mod_cast hlt
              linarith
            rw [abs_le]; constructor <;> linarith
          calc |t| ^ S.card * |((Y / ∏ p ∈ S, p : ℕ) : ℝ) - (Y : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)|
              ≤ |t| ^ S.card * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = |t| ^ S.card := mul_one _
  have hrhs : ∑ S ∈ P.powerset, |t| ^ S.card = (1 + |t|) ^ P.card := by
    have h := Finset.prod_one_add (s := P) (f := fun _ => |t|)
    rw [Finset.prod_const] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro S _; rw [Finset.prod_const]
  rw [← hrhs]
  exact hbound

/-- If `S` has natural density `δ` and for all `b ≥ 1`, `#(S ∩ [1, b)) ≤ α * b + R`, then `δ ≤ α`. -/
private lemma density_le_of_eventually_card_le {S : Set ℕ} {δ α R : ℝ}
    (hS : S.HasDensity δ)
    (hbound : ∀ b : ℕ, 1 ≤ b → ((S ∩ Set.Ico 1 b).ncard : ℝ) ≤ α * (b : ℝ) + R) :
    δ ≤ α := by
  have hlim : Tendsto (fun b : ℕ => α + (R + 1) / (b : ℝ)) atTop (𝓝 α) := by
    have h0 : Tendsto (fun b : ℕ => (R + 1) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (R + 1)
    simpa using h0.const_add α
  refine le_of_tendsto_of_tendsto hS hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with b hb
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hden : ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ) = b := by
    rw [Set.univ_inter]
    have hfin : (Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
      ext x; simp
    rw [hfin, Set.ncard_coe_finset, Finset.card_range]
  have hnum : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (S ∩ Set.Ico 1 b).ncard + 1 := by
    rw [Set.inter_univ]
    have hsub : S ∩ Set.Iio b ⊆ (S ∩ Set.Ico 1 b) ∪ {0} := by
      intro x hx
      rcases hx with ⟨hxS, hxb⟩
      by_cases hx0 : x = 0
      · right; exact hx0
      · left; exact ⟨hxS, Nat.one_le_iff_ne_zero.mpr hx0, hxb⟩
    have hfin1 : (S ∩ Set.Ico 1 b).Finite :=
      (Set.finite_Ico 1 b).subset Set.inter_subset_right
    calc (S ∩ Set.Iio b).ncard
        ≤ ((S ∩ Set.Ico 1 b) ∪ {0}).ncard := Set.ncard_le_ncard hsub (hfin1.union (Set.finite_singleton 0))
      _ ≤ (S ∩ Set.Ico 1 b).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
      _ = (S ∩ Set.Ico 1 b).ncard + 1 := by rw [Set.ncard_singleton]
  simp only [Set.partialDensity]
  rw [hden, div_le_iff₀ hb_pos]
  have hnum' : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤ ((S ∩ Set.Ico 1 b).ncard : ℝ) + 1 := by
    exact_mod_cast hnum
  have hle := hbound b hb
  have hmul : (α + (R + 1) / (b : ℝ)) * (b : ℝ) = α * (b : ℝ) + R + 1 := by
    field_simp; ring
  linarith

/-! ### Section 3: Halberstam–Richert upper bound for the multiplicative weight -/

/-- The multiplicative weight `f(d) = ∏_{p ∣ d} μ / (1 - (1 - μ) / p)` for `μ = 7/10`. -/
private noncomputable def multWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ)))

private lemma multWeight_factor_nonneg (p : ℕ) (hp : Nat.Prime p) :
    0 ≤ (7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < 1 - (3 / 10 : ℝ) / (p : ℝ) := by
    have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  exact div_nonneg (by norm_num) (le_of_lt hden)

private lemma multWeight_factor_le_one (p : ℕ) (hp : Nat.Prime p) :
    (7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ)) ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : (17 / 20 : ℝ) ≤ 1 - (3 / 10 : ℝ) / (p : ℝ) := by
    have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  rw [div_le_one (by linarith)]
  linarith

private lemma multWeight_nonneg (d : ℕ) : 0 ≤ multWeight d := by
  apply Finset.prod_nonneg
  intro p hp
  exact multWeight_factor_nonneg p (Nat.prime_of_mem_primeFactors hp)

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a t))
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hft hga

private lemma multWeight_le_one (d : ℕ) : multWeight d ≤ 1 := by
  have := finset_prod_le_prod_real d.primeFactors
    (fun p => (7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ))) (fun _ => 1)
    (fun p hp => multWeight_factor_nonneg p (Nat.prime_of_mem_primeFactors hp))
    (fun p hp => multWeight_factor_le_one p (Nat.prime_of_mem_primeFactors hp))
  simpa [multWeight] using this

private lemma multWeight_mul_prime_pow_le {p k m : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    multWeight (p ^ k * m) ≤ multWeight m := by
  unfold multWeight
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hm_ne : m ≠ 0 := by omega
  have hpf : (p ^ k * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hpk_ne hm_ne, Nat.primeFactors_pow p (by omega), hp.primeFactors]
    ext q; simp
  rw [hpf]
  by_cases hmem : p ∈ m.primeFactors
  · rw [Finset.insert_eq_of_mem hmem]
  · rw [Finset.prod_insert hmem]
    have h1 := multWeight_factor_le_one p hp
    have h2 : 0 ≤ ∏ q ∈ m.primeFactors, ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (q : ℝ))) :=
      multWeight_nonneg m
    calc ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ))) *
          ∏ q ∈ m.primeFactors, ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (q : ℝ)))
        ≤ 1 * ∏ q ∈ m.primeFactors, ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ q ∈ m.primeFactors, ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (q : ℝ))) := one_mul _

private lemma sum_multWeight_div_le_euler (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 + ((7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ))) / ((p : ℝ) - 1)) := by
  set P := (Finset.Icc 1 X).filter Nat.Prime
  let g : ℕ → ℝ := fun p => (7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ))
  let F : ℕ → ℕ → ℝ := fun p e => if e = 0 then 1 else g p / ((p : ℝ) ^ e)
  -- Step 1: For each p ∈ P, ∑_{e=0}^X F p e ≤ 1 + g p / (p - 1).
  have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.range (X + 1), F p e ≤ 1 + g p / ((p : ℝ) - 1) := by
    intro p hp
    have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hg_nn : 0 ≤ g p := multWeight_factor_nonneg p hp'
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    rw [Finset.sum_range_succ']
    simp only [F, ↓reduceIte, Nat.succ_ne_zero]
    rw [add_comm]
    refine add_le_add_right ?_ 1
    have hsum_eq : ∑ k ∈ Finset.range X, g p / (p : ℝ) ^ (k + 1) =
        (g p / (p : ℝ)) * ∑ k ∈ Finset.range X, (1 / (p : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ, one_div, inv_pow]
      ring
    rw [hsum_eq, geom_sum_eq (ne_of_lt (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1))]
    have hden : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1
      linarith
    have hnonneg : 0 ≤ (1 / (p : ℝ)) ^ X := by positivity
    have hle1 : ((1 / (p : ℝ)) ^ X - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
      rw [show ((1 / (p : ℝ)) ^ X - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ X) / (1 - 1 / (p : ℝ)) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
      apply div_le_div_of_nonneg_right _ (le_of_lt hden)
      linarith
    calc (g p / (p : ℝ)) * (((1 / (p : ℝ)) ^ X - 1) / (1 / (p : ℝ) - 1))
        ≤ (g p / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = g p / ((p : ℝ) - 1) := by field_simp
  -- Step 2: Expand ∏ p ∈ P, ∑ e ∈ range (X + 1), F p e using Fintype.prod_sum / Finset.prod_sum
  have hprod_le : ∏ p ∈ P, ∑ e ∈ Finset.range (X + 1), F p e ≤
      ∏ p ∈ P, (1 + g p / ((p : ℝ) - 1)) := by
    apply finset_prod_le_prod_real
    · intro p hp
      apply Finset.sum_nonneg
      intro e _
      by_cases he : e = 0
      · simp [F, he]
      · simp only [F, he, ↓reduceIte]
        have hp' := (Finset.mem_filter.mp hp).2
        have := multWeight_factor_nonneg p hp'
        positivity
    · exact hgeom
  refine le_trans ?_ hprod_le
  -- Embed m ∈ Icc 1 X into P.pi (fun _ => range (X + 1)) via m.factorization
  rw [Finset.prod_sum]
  let φ : ℕ → ∀ p ∈ P, ℕ := fun m p _ => m.factorization p
  have hmem_pi : ∀ m ∈ Finset.Icc 1 X, φ m ∈ P.pi (fun _ => Finset.range (X + 1)) := by
    intro m hm
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have hp' := (Finset.mem_filter.mp hp).2
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmX := (Finset.mem_Icc.mp hm).2
    have hpow_le : p ^ (m.factorization p) ≤ m :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    have hlt_pow : m.factorization p < p ^ (m.factorization p) := by
      have h1 : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hp'.two_le _)
    change m.factorization p < X + 1
    omega
  have hinj : Set.InjOn φ (Finset.Icc 1 X : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have hm1_ne : m1 ≠ 0 := by
      have := (Finset.mem_Icc.mp hm1).1; omega
    have hm2_ne : m2 ≠ 0 := by
      have := (Finset.mem_Icc.mp hm2).1; omega
    rw [← Nat.prod_factorization_pow_eq_self hm1_ne, ← Nat.prod_factorization_pow_eq_self hm2_ne]
    have hsub1 : m1.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans (Finset.mem_Icc.mp hm1).2⟩, hp.1⟩
    have hsub2 : m2.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans (Finset.mem_Icc.mp hm2).2⟩, hp.1⟩
    rw [Finsupp.prod_of_support_subset _ hsub1 _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ hsub2 _ (fun _ _ => pow_zero _)]
    apply Finset.prod_congr rfl
    intro p hp
    have := congr_fun (congr_fun heq p) hp
    simp only [φ] at this
    rw [this]
  have hval : ∀ m ∈ Finset.Icc 1 X,
      multWeight m / (m : ℝ) = ∏ p ∈ P.attach, F p.1 (φ m p.1 p.2) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm_ne : m ≠ 0 := by omega
    have hsub : m.primeFactors ⊆ P := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans (Finset.mem_Icc.mp hm).2⟩, hp.1⟩
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hm_ne
      have h' : (m : ℝ) = ((∏ p ∈ m.factorization.support, p ^ m.factorization p : ℕ) : ℝ) := by
        exact_mod_cast h.symm
      rw [h', Nat.support_factorization, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p _; push_cast; rfl
    rw [hm_eq, multWeight, ← Finset.prod_div_distrib, Finset.prod_attach (s := P) (f := fun p => F p (m.factorization p))]
    trans ∏ p ∈ m.primeFactors, F p (m.factorization p)
    · apply Finset.prod_congr rfl
      intro p hp
      have hne : m.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp)
      simp only [F, g, hne, ↓reduceIte]
    · exact Finset.prod_subset hsub (fun p _ hpnot => by
        have hzero : m.factorization p = 0 := by
          by_contra hne
          apply hpnot
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        simp [F, hzero])
  calc ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ)
      = ∑ m ∈ Finset.Icc 1 X, ∏ p ∈ P.attach, F p.1 (φ m p.1 p.2) :=
        Finset.sum_congr rfl hval
    _ = ∑ f ∈ (Finset.Icc 1 X).image φ, ∏ p ∈ P.attach, F p.1 (f p.1 p.2) := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (X + 1)), ∏ p ∈ P.attach, F p.1 (f p.1 p.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
          exact hmem_pi m hm
        · intro f _ _
          apply Finset.prod_nonneg
          intro p _
          by_cases he : f p.1 p.2 = 0
          · simp [F, he]
          · simp only [F, he, ↓reduceIte]
            have hp' := (Finset.mem_filter.mp p.2).2
            have := multWeight_factor_nonneg p.1 hp'
            positivity

/-- Quantitative upper bound `∑_{1 ≤ m ≤ X} multWeight m / m ≤ exp 36 * (log X)^(7/10)` for `X ≥ 3`. -/
private lemma sum_multWeight_div_le (X : ℕ) (hX : 3 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ) ≤ Real.exp 36 * (Real.log X) ^ (7 / 10 : ℝ) := by
  set P := (Finset.Icc 1 X).filter Nat.Prime
  let g : ℕ → ℝ := fun p => (7 / 10 : ℝ) / (1 - (3 / 10 : ℝ) / (p : ℝ))
  have h1 := sum_multWeight_div_le_euler X
  have h2 : ∏ p ∈ P, (1 + g p / ((p : ℝ) - 1)) ≤ Real.exp (∑ p ∈ P, g p / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    apply finset_prod_le_prod_real
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hgp := multWeight_factor_nonneg p hp'
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        linarith
      have : 0 ≤ g p / ((p : ℝ) - 1) := div_nonneg hgp (le_of_lt hp1)
      linarith
    · intro p _
      linarith [Real.add_one_le_exp (g p / ((p : ℝ) - 1))]
  -- Bound g p / (p - 1) ≤ (7/10) / p + 4 / (p * (p - 1))
  have hdiff : ∀ p ∈ P, g p / ((p : ℝ) - 1) ≤ (7 / 10 : ℝ) / (p : ℝ) + 4 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hden_pos : (0 : ℝ) < (p : ℝ) - 3 / 10 := by linarith
    have hgp_eq : g p / ((p : ℝ) - 1) = (7 / 10 : ℝ) * (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 3 / 10)) := by
      simp only [g]; field_simp
    rw [hgp_eq]
    have hsub : (7 / 10 : ℝ) * (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 3 / 10)) - (7 / 10 : ℝ) / (p : ℝ) =
        (7 / 10 : ℝ) * ((13 / 10 : ℝ) * (p : ℝ) - 3 / 10) /
          ((p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 3 / 10)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      congr 1 <;> ring
    have hle : (7 / 10 : ℝ) * ((13 / 10 : ℝ) * (p : ℝ) - 3 / 10) /
          ((p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 3 / 10)) ≤
        4 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlin : (7 / 10 : ℝ) * ((13 / 10 : ℝ) * (p : ℝ) - 3 / 10) ≤ 4 * ((p : ℝ) - 3 / 10) := by linarith
      have hfac : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) := by positivity
      calc (7 / 10 : ℝ) * ((13 / 10 : ℝ) * (p : ℝ) - 3 / 10) * ((p : ℝ) * ((p : ℝ) - 1))
          ≤ 4 * ((p : ℝ) - 3 / 10) * ((p : ℝ) * ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_right hlin hfac
        _ = 4 * ((p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 3 / 10)) := by ring
    linarith
  have htail : ∑ p ∈ P, (4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
    have hsub : ∑ p ∈ P, (4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Icc 2 X, (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.two_le, hp.1.2⟩
      · intro k hk _
        simp only [Finset.mem_Icc] at hk
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
        have : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        positivity
    have htele : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r < 2
        · have : r = 1 := by omega
          subst this; simp [Finset.Icc_self]; norm_num
        · push Not at hr
          rw [Finset.sum_Icc_succ_top (by omega), ih hr]
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          field_simp [hr0, hr1]; ring
    have h4 : ∑ k ∈ Finset.Icc 2 X, (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
        4 * ∑ k ∈ Finset.Icc 2 X, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h4, htele X (by omega)] at hsub
    have : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
    linarith
  have hmert := (abs_le.mp (mertens_second X hX)).2
  have hsum_le : ∑ p ∈ P, g p / ((p : ℝ) - 1) ≤ (7 / 10 : ℝ) * Real.log (Real.log X) + 36 := by
    calc ∑ p ∈ P, g p / ((p : ℝ) - 1)
        ≤ ∑ p ∈ P, ((7 / 10 : ℝ) / (p : ℝ) + 4 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hdiff
      _ = (7 / 10 : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P, (4 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (7 / 10 : ℝ) * (Real.log (Real.log X) + 40) + 4 := by linarith
      _ = (7 / 10 : ℝ) * Real.log (Real.log X) + 32 := by ring
      _ ≤ (7 / 10 : ℝ) * Real.log (Real.log X) + 36 := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  calc ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ)
      ≤ ∏ p ∈ P, (1 + g p / ((p : ℝ) - 1)) := h1
    _ ≤ Real.exp (∑ p ∈ P, g p / ((p : ℝ) - 1)) := h2
    _ ≤ Real.exp ((7 / 10 : ℝ) * Real.log (Real.log X) + 36) := Real.exp_le_exp.mpr hsum_le
    _ = Real.exp 36 * Real.exp (Real.log (Real.log X) * (7 / 10 : ℝ)) := by
        rw [Real.exp_add]; ring_nf
    _ = Real.exp 36 * (Real.log X) ^ (7 / 10 : ℝ) := by
        rw [Real.rpow_def_of_pos hlogX_pos]

/-- Halberstam–Richert upper bound: `∑_{1 ≤ d ≤ X} multWeight d ≤ (2 + 8 * exp 36) * X * (log X)^(-3/10)` for `X ≥ 3`. -/
private lemma halberstam_richert_bound (X : ℕ) (hX : 3 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, multWeight d ≤
      (2 + 8 * Real.exp 36) * (X : ℝ) * (Real.log X) ^ (-3 / 10 : ℝ) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hX_pos : (0 : ℝ) < X := by positivity
  -- Step 1: Bound ∑_{1 ≤ d ≤ X} multWeight d * log d ≤ 4 * X * ∑_{1 ≤ m ≤ X} multWeight m / m
  have hlog_sum : ∑ d ∈ Finset.Icc 1 X, multWeight d * Real.log d ≤
      4 * (X : ℝ) * ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ) := by
    have hlogd : ∀ d ∈ Finset.Icc 1 X,
        Real.log (d : ℝ) =
          ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 (Nat.log p X),
              if p ^ k ∣ d then Real.log (p : ℝ) else 0 := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdX := (Finset.mem_Icc.mp hd).2
      have hd_ne : d ≠ 0 := by omega
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
        have h := Nat.prod_factorization_pow_eq_self hd_ne
        have h' : (d : ℝ) = ((∏ p ∈ d.factorization.support, p ^ d.factorization p : ℕ) : ℝ) := by
          exact_mod_cast h.symm
        rw [h', Nat.support_factorization, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro p _; push_cast; rfl
      rw [hd_eq, Real.log_prod]
      · have hsub : d.primeFactors ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
          intro p hp
          rw [Nat.mem_primeFactors] at hp
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hdX⟩, hp.1⟩
        have hinner : ∀ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 (Nat.log p X), (if p ^ k ∣ d then Real.log (p : ℝ) else 0) =
            ((d.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          have hfilt : (Finset.Icc 1 (Nat.log p X)).filter (fun k => p ^ k ∣ d) =
              Finset.Icc 1 (d.factorization p) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hle_log : d.factorization p ≤ Nat.log p X := by
              have hpow : p ^ d.factorization p ≤ X :=
                (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)).trans hdX
              exact Nat.le_log_of_pow_le hp'.one_lt hpow
            rw [hp'.pow_dvd_iff_le_factorization hd_ne]
            omega
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
            Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner]
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro p _; rw [Real.log_pow]
        · intro p _ hpnot
          have hzero : d.factorization p = 0 := by
            by_contra hne
            apply hpnot
            rw [← Nat.support_factorization]
            exact Finsupp.mem_support_iff.mpr hne
          rw [hzero]; simp
      · intro p hp
        exact ne_of_gt (pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _)
    calc ∑ d ∈ Finset.Icc 1 X, multWeight d * Real.log d
        = ∑ d ∈ Finset.Icc 1 X,
            ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              ∑ k ∈ Finset.Icc 1 (Nat.log p X),
                if p ^ k ∣ d then multWeight d * Real.log (p : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [hlogd d hd, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> ring
      _ = ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 (Nat.log p X),
              ∑ d ∈ (Finset.Icc 1 X).filter (fun d => p ^ k ∣ d),
                multWeight d * Real.log (p : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      _ ≤ ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 (Nat.log p X),
              ∑ m ∈ Finset.Icc 1 (X / p ^ k),
                multWeight m * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          apply Finset.sum_le_sum
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hpk_pos : 0 < p ^ k := pow_pos hp'.pos k
          have hbij : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => p ^ k ∣ d),
                multWeight d * Real.log (p : ℝ) =
              ∑ m ∈ Finset.Icc 1 (X / p ^ k),
                multWeight (p ^ k * m) * Real.log (p : ℝ) := by
            refine Finset.sum_bij (fun d _ => d / p ^ k) ?_ ?_ ?_ ?_
            · intro d hd
              simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
              rcases hd.2 with ⟨m, rfl⟩
              have hm1 : 1 ≤ m := by
                rcases Nat.eq_zero_or_pos m with rfl | hmpos
                · simp at hd
                · exact hmpos
              rw [Nat.mul_div_cancel_left m hpk_pos]
              exact ⟨hm1, (Nat.le_div_iff_mul_le hpk_pos).mpr (by rw [mul_comm]; exact hd.1.2)⟩
            · intro d1 hd1 d2 hd2 h
              simp only [Finset.mem_filter] at hd1 hd2
              rw [← Nat.mul_div_cancel' hd1.2, ← Nat.mul_div_cancel' hd2.2, h]
            · intro m hm
              simp only [Finset.mem_Icc] at hm
              refine ⟨p ^ k * m, ?_, Nat.mul_div_cancel_left m hpk_pos⟩
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨Nat.mul_pos hpk_pos hm.1,
                by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpk_pos).mp hm.2⟩,
                dvd_mul_right _ _⟩
            · intro d hd
              simp only [Finset.mem_filter] at hd
              rw [Nat.mul_div_cancel' hd.2]
          rw [hbij]
          apply Finset.sum_le_sum
          intro m hm
          have hm1 := (Finset.mem_Icc.mp hm).1
          exact mul_le_mul_of_nonneg_right (multWeight_mul_prime_pow_le hp' hk1 hm1)
            (Real.log_nonneg (by exact_mod_cast hp'.one_le))
      _ = ∑ m ∈ Finset.Icc 1 X,
            multWeight m *
              ∑ p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime,
                ((Nat.log p (X / m) : ℕ) : ℝ) * Real.log (p : ℝ) := by
          -- Rewrite each inner sum over m ∈ Icc 1 X with indicator p^k ≤ X/m
          have hrew : ∀ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              ∑ k ∈ Finset.Icc 1 (Nat.log p X), ∑ m ∈ Finset.Icc 1 (X / p ^ k),
                multWeight m * Real.log (p : ℝ) =
              ∑ m ∈ Finset.Icc 1 X,
                multWeight m * (if p ≤ X / m then ((Nat.log p (X / m) : ℕ) : ℝ) * Real.log (p : ℝ) else 0) := by
            intro p hp
            have hp' := (Finset.mem_filter.mp hp).2
            have hstep : ∀ k ∈ Finset.Icc 1 (Nat.log p X),
                ∑ m ∈ Finset.Icc 1 (X / p ^ k), multWeight m * Real.log (p : ℝ) =
                ∑ m ∈ Finset.Icc 1 X, if p ^ k ≤ X / m then multWeight m * Real.log (p : ℝ) else 0 := by
              intro k hk
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext m
              simp only [Finset.mem_filter, Finset.mem_Icc]
              have hpk_pos : 0 < p ^ k := pow_pos hp'.pos k
              constructor
              · intro ⟨hm1, hmk⟩
                have hmX : m ≤ X := hmk.trans (Nat.div_le_self X (p ^ k))
                have hmul : m * p ^ k ≤ X := (Nat.le_div_iff_mul_le hpk_pos).mp hmk
                exact ⟨⟨hm1, hmX⟩, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)⟩
              · intro ⟨⟨hm1, _⟩, hpk_le⟩
                have hmul : p ^ k * m ≤ X := (Nat.le_div_iff_mul_le (by omega)).mp hpk_le
                exact ⟨hm1, (Nat.le_div_iff_mul_le hpk_pos).mpr (by rw [mul_comm]; exact hmul)⟩
            rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m hm
            have hm1 := (Finset.mem_Icc.mp hm).1
            by_cases hpm : p ≤ X / m
            · simp only [hpm, ↓reduceIte]
              have hfilt : (Finset.Icc 1 (Nat.log p X)).filter (fun k => p ^ k ≤ X / m) =
                  Finset.Icc 1 (Nat.log p (X / m)) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_Icc]
                have hlog_le : Nat.log p (X / m) ≤ Nat.log p X :=
                  Nat.log_mono_right (Nat.div_le_self X m)
                have hxm_ne : X / m ≠ 0 := by
                  have := hp'.pos; omega
                constructor
                · rintro ⟨⟨hk1, _⟩, hpow⟩
                  exact ⟨hk1, Nat.le_log_of_pow_le hp'.one_lt hpow⟩
                · rintro ⟨hk1, hklog⟩
                  exact ⟨⟨hk1, hklog.trans hlog_le⟩,
                    (Nat.pow_le_pow_right hp'.pos hklog).trans (Nat.pow_log_le_self p hxm_ne)⟩
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
                Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              ring
            · simp only [hpm, ↓reduceIte, mul_zero]
              apply Finset.sum_eq_zero
              intro k hk
              have hk1 := (Finset.mem_Icc.mp hk).1
              have hnot : ¬ p ^ k ≤ X / m := by
                intro hpow
                have : p ≤ p ^ k := le_self_pow₀ hp'.one_le (by omega)
                omega
              simp only [hnot, ↓reduceIte]
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m hm
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hxm_le : X / m ≤ X := Nat.div_le_self X m
          constructor
          · rintro ⟨⟨⟨h1, _⟩, hp⟩, h2⟩; exact ⟨⟨h1, h2⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨h1, h2.trans hxm_le⟩, hp⟩, h2⟩
      _ ≤ ∑ m ∈ Finset.Icc 1 X, multWeight m * (4 * ((X / m : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro m _
          exact mul_le_mul_of_nonneg_left (psi_le (X / m)) (multWeight_nonneg m)
      _ ≤ ∑ m ∈ Finset.Icc 1 X, multWeight m * (4 * ((X : ℝ) / (m : ℝ))) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
          have hdiv : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm0]; exact_mod_cast Nat.div_mul_le_self X m
          exact mul_le_mul_of_nonneg_left (by linarith) (multWeight_nonneg m)
      _ = 4 * (X : ℝ) * ∑ m ∈ Finset.Icc 1 X, multWeight m / (m : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _; ring
  -- Step 2: Split d ≤ sqrt X and d > sqrt X
  have hsplit : ∑ d ∈ Finset.Icc 1 X, multWeight d =
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), multWeight d) +
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), multWeight d) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hpart1 : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), multWeight d ≤
      2 * (X : ℝ) * (Real.log X) ^ (-3 / 10 : ℝ) := by
    have hcard : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), multWeight d ≤
        (Nat.sqrt X : ℝ) := by
      calc ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), multWeight d
          ≤ ∑ _d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => multWeight_le_one d)
        _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt X), (1 : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
              exact ⟨hd.1.1, hd.2⟩
            · intro _ _ _; norm_num
        _ = (Nat.sqrt X : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le X
    have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.sqrt X := by
      have hpos : (0 : ℝ) < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have h1 : Real.log (Real.sqrt X) ≤ Real.sqrt X := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hsq : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt X) := by
        rw [Real.log_sqrt (le_of_lt hX_pos)]; ring
      linarith
    have hsqrt_div : Real.sqrt X ≤ 2 * (X : ℝ) / Real.log X := by
      rw [le_div_iff₀ hlogX_pos]
      have : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
      nlinarith
    have hrpow_ge : (1 : ℝ) / Real.log X ≤ (Real.log X) ^ (-3 / 10 : ℝ) := by
      have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
        have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
        have he : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num))
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
          _ ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h3
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
    calc ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ≤ Nat.sqrt X), multWeight d
        ≤ Real.sqrt X := hcard.trans hsqrt_le
      _ ≤ 2 * (X : ℝ) * (1 / Real.log X) := by linarith [show 2 * (X : ℝ) / Real.log X = 2 * (X : ℝ) * (1 / Real.log X) by ring]
      _ ≤ 2 * (X : ℝ) * (Real.log X) ^ (-3 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
  have hpart2 : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), multWeight d ≤
      8 * Real.exp 36 * (X : ℝ) * (Real.log X) ^ (-3 / 10 : ℝ) := by
    have hhalf : (Real.log X / 2) *
        ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), multWeight d ≤
        ∑ d ∈ Finset.Icc 1 X, multWeight d * Real.log d := by
      rw [Finset.mul_sum]
      calc ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), (Real.log X / 2) * multWeight d
          ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), multWeight d * Real.log d := by
            apply Finset.sum_le_sum
            intro d hd
            simp only [Finset.mem_filter, Finset.mem_Icc] at hd
            have hd_gt : Real.sqrt X ≤ (d : ℝ) := by
              rw [Real.sqrt_le_left (Nat.cast_nonneg d), sq]
              have hlt : X < d * d := by
                have := Nat.lt_succ_sqrt X
                nlinarith
              exact_mod_cast le_of_lt hlt
            have hlogd_ge : Real.log X / 2 ≤ Real.log d := by
              have hsq : Real.log (Real.sqrt X) = Real.log X / 2 := by
                rw [Real.log_sqrt (le_of_lt hX_pos)]
              rw [← hsq]
              exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hd_gt
            nlinarith [multWeight_nonneg d]
        _ ≤ ∑ d ∈ Finset.Icc 1 X, multWeight d * Real.log d := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro d hd _
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            exact mul_nonneg (multWeight_nonneg d) (Real.log_nonneg hd1)
    have hbound := hhalf.trans (hlog_sum.trans
      (mul_le_mul_of_nonneg_left (sum_multWeight_div_le X hX) (by positivity)))
    have hrpow_id : (Real.log X) ^ (7 / 10 : ℝ) / Real.log X = (Real.log X) ^ (-3 / 10 : ℝ) := by
      rw [← Real.rpow_sub_one (ne_of_gt hlogX_pos)]
      congr 1; norm_num
    have hmul_le : ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d ≤ Nat.sqrt X), multWeight d ≤
        (4 * (X : ℝ) * (Real.exp 36 * (Real.log X) ^ (7 / 10 : ℝ))) / (Real.log X / 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsimp : (4 * (X : ℝ) * (Real.exp 36 * (Real.log X) ^ (7 / 10 : ℝ))) / (Real.log X / 2) =
        8 * Real.exp 36 * (X : ℝ) * ((Real.log X) ^ (7 / 10 : ℝ) / Real.log X) := by
      field_simp; ring
    rw [hsimp, hrpow_id] at hmul_le
    exact hmul_le
  linarith

/-! ### Section 4: Exact Selberg upper bound sieve for all primes `p ≤ z` -/

/-- The finite set of squarefree integers in `[1, z]`. -/
private noncomputable def sqfreeIcc (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

/-- The Selberg denominator `G(z) = ∑_{r ∈ sqfreeIcc z} 1 / φ(r)`. -/
private noncomputable def selbergG (z : ℕ) : ℝ :=
  ∑ r ∈ sqfreeIcc z, (1 : ℝ) / (Nat.totient r : ℝ)

/-- A squarefree natural number equals the product of its prime factors. -/
private lemma squarefree_eq_prod_primeFactors {r : ℕ} (hr : Squarefree r) :
    r = ∏ p ∈ r.primeFactors, p := by
  have hr_ne : r ≠ 0 := hr.ne_zero
  have h := Nat.prod_factorization_pow_eq_self hr_ne
  conv_lhs => rw [← h]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hge1 : 1 ≤ r.factorization p := by
    have := Finsupp.mem_support_iff.mp (Nat.support_factorization r ▸ hp); omega
  have hle1 : r.factorization p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpp : p * p ∣ r := by
      rw [← sq]
      exact (hp'.pow_dvd_iff_le_factorization hr_ne).mpr hgt
    exact hp'.ne_one (Nat.isUnit_iff.mp (hr p hpp))
  rw [show r.factorization p = 1 by omega, pow_one]

/-- For squarefree `r`, `φ(r) = ∏_{p ∈ r.primeFactors} (p - 1)`. -/
private lemma totient_eq_prod_sub_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h1 : r = ∏ p ∈ r.primeFactors, p := squarefree_eq_prod_primeFactors hr
  have hgen : ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p t hpnot ih =>
      rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot]
      have hp' : Nat.Prime p := hs p (Finset.mem_insert_self p t)
      have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' : Nat.Prime q := hs q (Finset.mem_insert_of_mem hq)
        have hne : p ≠ q := fun h => hpnot (h ▸ hq)
        exact hp'.coprime_iff_not_dvd.mpr fun hd =>
          hne ((hq'.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one)
      rw [Nat.totient_mul hcop, Nat.totient_prime hp',
        ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
  conv_lhs => rw [h1]
  exact hgen r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : Nat.Prime p) (s : Finset ι)
    (f : ι → ℕ) : p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- Selberg denominator lower bound: `Real.log z ≤ selbergG z` for `z ≥ 1`. -/
private lemma log_le_selbergG (z : ℕ) (hz : 1 ≤ z) : Real.log (z : ℝ) ≤ selbergG z := by
  -- Step 1: log z ≤ ∑_{k=1}^z 1/k
  have hharm : Real.log (z : ℝ) ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) := by
    have hlog_step : ∀ k : ℕ, 1 ≤ k →
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp; ring
      linarith
    have htele : ∑ k ∈ Finset.Icc 1 z, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        Real.log ((z + 1 : ℕ) : ℝ) := by
      induction z with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp [Finset.Icc_self]; norm_num
        · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          ring
    have hle1 : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ z)
    calc Real.log (z : ℝ)
        ≤ Real.log ((z + 1 : ℕ) : ℝ) := hle1
      _ = ∑ k ∈ Finset.Icc 1 z, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := htele.symm
      _ ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum (fun k hk => hlog_step k (Finset.mem_Icc.mp hk).1)
  refine hharm.trans ?_
  -- Step 2: Group k ∈ Icc 1 z by its radical rad(k) = ∏ p ∈ k.primeFactors, p ∈ sqfreeIcc z
  let rad : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors, p
  have hrad_mem : ∀ k ∈ Finset.Icc 1 z, rad k ∈ sqfreeIcc z := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkz := (Finset.mem_Icc.mp hk).2
    simp only [sqfreeIcc, Finset.mem_filter, Finset.mem_Icc]
    have hrad_dvd : rad k ∣ k := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)
      · intro p hp; exact Nat.dvd_of_mem_primeFactors hp
    have hrad_pos : 0 < rad k := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    refine ⟨⟨hrad_pos, (Nat.le_of_dvd (by omega) hrad_dvd).trans hkz⟩, ?_⟩
    -- rad k is squarefree as a product of distinct primes
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hpp : p ∣ rad k := dvd_trans (dvd_mul_left p p) hdvd
    have hpmem : p ∈ k.primeFactors := by
      rcases (prime_dvd_finset_prod_iff hp _ _).mp hpp with ⟨q, hq, hpq⟩
      have hq' := Nat.prime_of_mem_primeFactors hq
      have : p = q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
      exact this ▸ hq
    have hsplit : rad k = p * ∏ q ∈ k.primeFactors.erase p, q := (Finset.mul_prod_erase _ _ hpmem).symm
    rw [hsplit] at hdvd
    have hp_dvd_rest : p ∣ ∏ q ∈ k.primeFactors.erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    rcases (prime_dvd_finset_prod_iff hp _ _).mp hp_dvd_rest with ⟨q, hq, hpq⟩
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have : p = q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    exact (Finset.ne_of_mem_erase hq) this.symm
  have hfiber : ∀ r ∈ sqfreeIcc z,
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), (1 : ℝ) / (k : ℝ) ≤
      (1 : ℝ) / (Nat.totient r : ℝ) := by
    intro r hr
    have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2
    have htot := totient_eq_prod_sub_one_of_squarefree hr_sq
    rw [htot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    have hprod_ge : ∏ p ∈ r.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e ≤
        ∏ p ∈ r.primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ := by
      apply finset_prod_le_prod_real
      · intro p _; apply Finset.sum_nonneg; intro e _; positivity
      · intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
        have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp'.one_le]; simp
        rw [hp_cast, inv_eq_one_div]
        have hshift : ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e =
            (1 / (p : ℝ)) * ∑ j ∈ Finset.range z, (1 / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
          · intro e1 he1 e2 he2 h; simp only [Finset.mem_Icc] at he1 he2; omega
          · intro j hj; refine ⟨j + 1, ?_, by omega⟩
            simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro e he; simp only [Finset.mem_Icc] at he
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
            rw [one_div, one_div, inv_pow, mul_inv]; ring
        rw [hshift, geom_sum_eq (ne_of_lt (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1))]
        have hden : 0 < 1 - 1 / (p : ℝ) := by
          have : 1 / (p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1
          linarith
        have hnonneg : 0 ≤ (1 / (p : ℝ)) ^ z := by positivity
        have hle1 : ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
          rw [show ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) =
              (1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring]
          apply div_le_div_of_nonneg_right _ (le_of_lt hden)
          linarith
        calc (1 / (p : ℝ)) * (((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1))
            ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = 1 / ((p : ℝ) - 1) := by field_simp
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_sum]
    let ψ : ℕ → ∀ p ∈ r.primeFactors, ℕ := fun k p _ => k.factorization p
    have hpf_eq : ∀ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), k.primeFactors = r.primeFactors := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [← hk.2]
      ext p
      simp only [rad, Nat.mem_primeFactors]
      constructor
      · intro hp
        have hp' := hp.1
        exact ⟨hp', Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr hp),
          ne_of_gt (Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos))⟩
      · rintro ⟨hp', hdvd, _⟩
        rcases (prime_dvd_finset_prod_iff hp' _ _).mp hdvd with ⟨q, hq, hpq⟩
        have hq' := Nat.prime_of_mem_primeFactors hq
        have : p = q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp'.ne_one
        exact this ▸ Nat.mem_primeFactors.mp hq
    have hmem_pi : ∀ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r),
        ψ k ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 z) := by
      intro k hk
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_Icc]
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hkz := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hpk : p ∈ k.primeFactors := (hpf_eq k hk).symm ▸ hp
      have hp' := Nat.prime_of_mem_primeFactors hpk
      have hge1 : 1 ≤ k.factorization p := by
        have := Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hpk); omega
      have hpow_le : p ^ k.factorization p ≤ k :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
      have hlt_pow : k.factorization p < p ^ k.factorization p :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp'.two_le _)
      exact ⟨hge1, by simp only [ψ]; omega⟩
    have hinj : Set.InjOn ψ (((Finset.Icc 1 z).filter (fun k => rad k = r)) : Set ℕ) := by
      intro k1 hk1 k2 hk2 heq
      have hk1_ne : k1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).1; omega
      have hk2_ne : k2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1; omega
      rw [← Nat.prod_factorization_pow_eq_self hk1_ne, ← Nat.prod_factorization_pow_eq_self hk2_ne,
        Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization,
        hpf_eq k1 hk1, hpf_eq k2 hk2]
      apply Finset.prod_congr rfl
      intro p hp
      have := congr_fun (congr_fun heq p) hp
      simp only [ψ] at this; rw [this]
    have hval : ∀ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r),
        (1 : ℝ) / (k : ℝ) = ∏ p ∈ r.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (ψ k p.1 p.2) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk_ne : k ≠ 0 := by omega
      have hk_eq : (k : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (k.factorization p) := by
        have h := Nat.prod_factorization_pow_eq_self hk_ne
        have h' : (k : ℝ) = ((∏ p ∈ k.factorization.support, p ^ k.factorization p : ℕ) : ℝ) := by
          exact_mod_cast h.symm
        rw [h', Nat.support_factorization, hpf_eq k hk, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro p _; push_cast; rfl
      rw [hk_eq, Finset.prod_attach (s := r.primeFactors) (f := fun p => (1 : ℝ) / (p : ℝ) ^ (k.factorization p)),
        Finset.prod_div_distrib, Finset.prod_const_one]
    calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), (1 : ℝ) / (k : ℝ)
        = ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r),
            ∏ p ∈ r.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (ψ k p.1 p.2) :=
          Finset.sum_congr rfl hval
      _ = ∑ f ∈ ((Finset.Icc 1 z).filter (fun k => rad k = r)).image ψ,
            ∏ p ∈ r.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p.1 p.2) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ f ∈ r.primeFactors.pi (fun _ => Finset.Icc 1 z),
            ∏ p ∈ r.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p.1 p.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
            exact hmem_pi k hk
          · intro f _ _
            apply Finset.prod_nonneg; intro p _; positivity
  calc ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ)
      = ∑ r ∈ sqfreeIcc z, ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = r), (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    _ ≤ ∑ r ∈ sqfreeIcc z, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_le_sum hfiber

/-- Exact Selberg upper bound sieve: the number of integers in `(A, A + L]` with no prime factor `≤ z`
is at most `L / log z + z ^ 2` for `z ≥ 2`. -/
private lemma selberg_sieve_interval (A L z : ℕ) (hz : 2 ≤ z) :
    (((Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d)).card : ℝ) ≤
      (L : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2 := by
  have hG_ge : Real.log (z : ℝ) ≤ selbergG z := log_le_selbergG z (by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hG_pos : 0 < selbergG z := lt_of_lt_of_le hlogz_pos hG_ge
  let mob : ℕ → ℝ := fun d => (-1 : ℝ) ^ d.primeFactors.card
  let lam : ℕ → ℝ := fun d =>
    (mob d * (d : ℝ) / selbergG z) *
      ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient m : ℝ)
  -- (a) lam 1 = 1
  have hlam1 : lam 1 = 1 := by
    simp only [lam, mob, Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
      one_mul]
    have hfilt : (sqfreeIcc z).filter (1 ∣ ·) = sqfreeIcc z := by
      ext m; simp
    rw [hfilt]
    change (1 / selbergG z) * selbergG z = 1
    field_simp
  -- (b) |lam d| ≤ 1 for all d ∈ sqfreeIcc z
  have hlam_abs : ∀ d ∈ sqfreeIcc z, |lam d| ≤ 1 := by
    intro d hd
    have hd_sq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have htot_d_pos : (0 : ℝ) < Nat.totient d := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
    have hmob_abs : |mob d| = 1 := by simp [mob]
    have hsum_nn : 0 ≤ ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient m : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have habs_eq : |lam d| = ((d : ℝ) / selbergG z) *
        ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient m : ℝ) := by
      simp only [lam, abs_mul, abs_div, hmob_abs, one_mul, abs_of_pos hd_pos_real,
        abs_of_pos hG_pos, abs_of_nonneg hsum_nn]
    rw [habs_eq]
    -- Rewrite ∑_{d ∣ m, m ∈ sqfreeIcc z} 1/φ(m) = (1/φ(d)) * ∑_{q ∈ Q} 1/φ(q)
    set Q := (sqfreeIcc (z / d)).filter (fun q => Nat.Coprime d q)
    have hq_sum : ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), (1 : ℝ) / (Nat.totient m : ℝ) =
        (1 / (Nat.totient d : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / (Nat.totient q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, sqfreeIcc, Finset.mem_Icc, Q] at hm ⊢
        rcases hm.2 with ⟨q, rfl⟩
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hm
          · exact hqp
        rw [Nat.mul_div_cancel_left q hd_pos]
        have hq_sq : Squarefree q := hm.1.2.squarefree_of_dvd (dvd_mul_left q d)
        have hcop : Nat.Coprime d q := by
          by_contra hnc
          have hg : 1 < Nat.gcd d q := by
            have hne := hnc
            have hpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd_pos
            rw [Nat.Coprime] at hne; omega
          rcases Nat.exists_prime_and_dvd (by omega : Nat.gcd d q ≠ 1) with ⟨p, hp, hpg⟩
          have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d q)
          have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right d q)
          exact hp.ne_one (Nat.isUnit_iff.mp (hm.1.2 p (mul_dvd_mul hpd hpq)))
        exact ⟨⟨⟨hq_pos, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hm.1.1.2)⟩, hq_sq⟩, hcop⟩
      · intro m1 hm1 m2 hm2 h
        simp only [Finset.mem_filter] at hm1 hm2
        rw [← Nat.mul_div_cancel' hm1.2, ← Nat.mul_div_cancel' hm2.2, h]
      · intro q hq
        simp only [Q, Finset.mem_filter, sqfreeIcc, Finset.mem_Icc] at hq
        refine ⟨d * q, ?_, Nat.mul_div_cancel_left q hd_pos⟩
        simp only [Finset.mem_filter, sqfreeIcc, Finset.mem_Icc]
        have hdq_sq : Squarefree (d * q) := (Nat.squarefree_mul hq.2).mpr ⟨hd_sq, hq.1.2⟩
        exact ⟨⟨⟨Nat.mul_pos hd_pos hq.1.1.1,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hq.1.1.2⟩, hdq_sq⟩,
          dvd_mul_right d q⟩
      · intro m hm
        simp only [Finset.mem_filter, sqfreeIcc] at hm
        rcases hm.2 with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left q hd_pos]
        have hcop : Nat.Coprime d q := by
          by_contra hnc
          have hpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd_pos
          rw [Nat.Coprime] at hnc
          rcases Nat.exists_prime_and_dvd (by omega : Nat.gcd d q ≠ 1) with ⟨p, hp, hpg⟩
          exact hp.ne_one (Nat.isUnit_iff.mp (hm.1.2 p (mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left d q))
            (dvd_trans hpg (Nat.gcd_dvd_right d q)))))
        rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
    -- Show (d / φ(d)) * ∑_{q ∈ Q} 1/φ(q) ≤ G(z) via ∑_{r ∣ d} 1/φ(r) = d/φ(d)
    have hdiv_sum : ∑ r ∈ d.divisors, (1 : ℝ) / (Nat.totient r : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
      have hd_eq : d = ∏ p ∈ d.primeFactors, p := squarefree_eq_prod_primeFactors hd_sq
      have htot_d := totient_eq_prod_sub_one_of_squarefree hd_sq
      have hrhs : (d : ℝ) / (Nat.totient d : ℝ) =
          ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        rw [htot_d]
        conv_lhs => arg 1; rw [hd_eq]
        rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp'.one_le]; simp
        have hne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
          linarith
        rw [hp1]; field_simp; ring
      rw [hrhs, Finset.prod_one_add]
      refine Finset.sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hd_sq.ne_zero
      · intro r1 hr1 r2 hr2 heq
        have hr1_sq : Squarefree r1 := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr1)
        have hr2_sq : Squarefree r2 := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr2)
        rw [squarefree_eq_prod_primeFactors hr1_sq, squarefree_eq_prod_primeFactors hr2_sq, heq]
      · intro S hS
        have hSsub := Finset.mem_powerset.mp hS
        set r := ∏ p ∈ S, p
        have hr_dvd : r ∣ d := by
          rw [hd_eq]; exact Finset.prod_dvd_prod_of_subset S d.primeFactors id hSsub
        have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd hr_dvd
        refine ⟨r, Nat.mem_divisors.mpr ⟨hr_dvd, hd_sq.ne_zero⟩, ?_⟩
        ext p
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp', hpdvd, _⟩
          rcases (prime_dvd_finset_prod_iff hp' _ _).mp hpdvd with ⟨q, hq, hpq⟩
          have hq' := Nat.prime_of_mem_primeFactors (hSsub hq)
          have : p = q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp'.ne_one
          exact this ▸ hq
        · intro hpS
          have hp' := Nat.prime_of_mem_primeFactors (hSsub hpS)
          exact ⟨hp', Finset.dvd_prod_of_mem _ hpS, hr_sq.ne_zero⟩
      · intro r hr
        have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
        rw [totient_eq_prod_sub_one_of_squarefree hr_sq, Nat.cast_prod,
          Finset.prod_div_distrib, Finset.prod_const_one]
    have hmul_le_G : ((d : ℝ) / (Nat.totient d : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / (Nat.totient q : ℝ) ≤
        selbergG z := by
      rw [← hdiv_sum, Finset.sum_mul_sum]
      let f : ℕ × ℕ → ℕ := fun rq => rq.1 * rq.2
      have hmaps : ∀ rq ∈ d.divisors ×ˢ Q, f rq ∈ sqfreeIcc z := by
        intro ⟨r, q⟩ hrq
        simp only [Finset.mem_product, Nat.mem_divisors, Q, Finset.mem_filter, sqfreeIcc, Finset.mem_Icc] at hrq ⊢
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrq.1.1 hd_pos
        have hr_le : r ≤ d := Nat.le_of_dvd hd_pos hrq.1.1
        have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd hrq.1.1
        have hcop : Nat.Coprime r q := hrq.2.2.coprime_dvd_left hrq.1.1
        have hrq_le : r * q ≤ z := by
          calc r * q ≤ d * q := Nat.mul_le_mul_right q hr_le
            _ ≤ d * (z / d) := Nat.mul_le_mul_left d hrq.2.1.1.2
            _ ≤ z := Nat.mul_div_le z d
        exact ⟨⟨Nat.mul_pos hr_pos hrq.2.1.1.1, hrq_le⟩, (Nat.squarefree_mul hcop).mpr ⟨hr_sq, hrq.2.1.2⟩⟩
      have hinj : ∀ a ∈ d.divisors ×ˢ Q, ∀ b ∈ d.divisors ×ˢ Q, f a = f b → a = b := by
        intro ⟨r1, q1⟩ h1 ⟨r2, q2⟩ h2 heq
        have h1' := Finset.mem_product.mp h1
        have h2' := Finset.mem_product.mp h2
        have hr1 : r1 ∣ d := (Nat.mem_divisors.mp h1'.1).1
        have hr2 : r2 ∣ d := (Nat.mem_divisors.mp h2'.1).1
        have hcop1 : Nat.Coprime d q1 := (Finset.mem_filter.mp h1'.2).2
        have hcop2 : Nat.Coprime d q2 := (Finset.mem_filter.mp h2'.2).2
        simp only [f] at heq
        have h12 : r1 ∣ r2 := (hcop2.coprime_dvd_left hr1).dvd_of_dvd_mul_right ⟨q1, heq.symm⟩
        have h21 : r2 ∣ r1 := (hcop1.coprime_dvd_left hr2).dvd_of_dvd_mul_right ⟨q2, heq⟩
        have hreq : r1 = r2 := Nat.dvd_antisymm h12 h21
        have hr1_pos : 0 < r1 := Nat.pos_of_dvd_of_pos hr1 hd_pos
        have hqeq : q1 = q2 := Nat.eq_of_mul_eq_mul_left hr1_pos (hreq ▸ heq)
        exact Prod.ext hreq hqeq
      have hterm_eq : ∀ rq ∈ d.divisors ×ˢ Q,
          (1 : ℝ) / (Nat.totient rq.1 : ℝ) * ((1 : ℝ) / (Nat.totient rq.2 : ℝ)) =
          (1 : ℝ) / (Nat.totient (f rq) : ℝ) := by
        intro ⟨r, q⟩ hrq
        simp only [Finset.mem_product, Nat.mem_divisors, Q, Finset.mem_filter] at hrq
        have hcop : Nat.Coprime r q := hrq.2.2.coprime_dvd_left hrq.1.1
        simp only [f, Nat.totient_mul hcop, Nat.cast_mul]; ring
      rw [← Finset.sum_product']
      calc ∑ rq ∈ d.divisors ×ˢ Q, (1 : ℝ) / (Nat.totient rq.1 : ℝ) * ((1 : ℝ) / (Nat.totient rq.2 : ℝ))
          = ∑ rq ∈ d.divisors ×ˢ Q, (1 : ℝ) / (Nat.totient (f rq) : ℝ) := Finset.sum_congr rfl hterm_eq
        _ = ∑ m ∈ (d.divisors ×ˢ Q).image f, (1 : ℝ) / (Nat.totient m : ℝ) := by
            rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
        _ ≤ selbergG z := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨rq, hrq, rfl⟩
              exact hmaps rq hrq
            · intro _ _ _; positivity
    rw [hq_sum]
    have hrew : ((d : ℝ) / selbergG z) * ((1 / (Nat.totient d : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / (Nat.totient q : ℝ)) =
        (((d : ℝ) / (Nat.totient d : ℝ)) * ∑ q ∈ Q, (1 : ℝ) / (Nat.totient q : ℝ)) / selbergG z := by
      ring
    rw [hrew, div_le_one hG_pos]
    exact hmul_le_G
  -- (c) Quadratic form identity: ∑_{d1, d2 ∈ sqfreeIcc z} lam d1 * lam d2 / lcm d1 d2 = 1 / G(z)
  have hquad : ∑ d1 ∈ sqfreeIcc z, ∑ d2 ∈ sqfreeIcc z,
      lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) = 1 / selbergG z := by
    -- Helper: y(r) = ∑_{d ∈ sqfreeIcc z, r ∣ d} lam d / d = mob r / (G(z) * φ(r))
    have hy : ∀ r ∈ sqfreeIcc z,
        ∑ d ∈ (sqfreeIcc z).filter (r ∣ ·), lam d / (d : ℝ) =
        mob r / (selbergG z * (Nat.totient r : ℝ)) := by
      intro r hr
      have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2
      have hstep1 : ∑ d ∈ (sqfreeIcc z).filter (r ∣ ·), lam d / (d : ℝ) =
          (1 / selbergG z) * ∑ d ∈ (sqfreeIcc z).filter (r ∣ ·),
            ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), mob d / (Nat.totient m : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        simp only [lam]
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        field_simp
      rw [hstep1]
      -- Swap sums over d and m: r ∣ d ∣ m
      have hswap : ∑ d ∈ (sqfreeIcc z).filter (r ∣ ·),
            ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), mob d / (Nat.totient m : ℝ) =
          ∑ m ∈ (sqfreeIcc z).filter (r ∣ ·),
            ((1 : ℝ) / (Nat.totient m : ℝ)) *
              ∑ d ∈ (sqfreeIcc z).filter (fun d => r ∣ d ∧ d ∣ m), mob d := by
        have hl : ∀ d ∈ (sqfreeIcc z).filter (r ∣ ·),
            ∑ m ∈ (sqfreeIcc z).filter (d ∣ ·), mob d / (Nat.totient m : ℝ) =
            ∑ m ∈ (sqfreeIcc z).filter (r ∣ ·), if d ∣ m then mob d / (Nat.totient m : ℝ) else 0 := by
          intro d hd
          have hrd := (Finset.mem_filter.mp hd).2
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext m
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hm, hdm⟩; exact ⟨⟨hm, dvd_trans hrd hdm⟩, hdm⟩
          · intro ⟨⟨hm, _⟩, hdm⟩; exact ⟨hm, hdm⟩
        rw [Finset.sum_congr rfl hl, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt_eq : ((sqfreeIcc z).filter (r ∣ ·)).filter (· ∣ m) =
            (sqfreeIcc z).filter (fun d => r ∣ d ∧ d ∣ m) := by
          ext d; simp [and_assoc]
        rw [hfilt_eq]
        apply Finset.sum_congr rfl
        intro d _; ring
      rw [hswap]
      -- Inner sum over r ∣ d ∣ m equals mob r if m = r else 0
      have hinner : ∀ m ∈ (sqfreeIcc z).filter (r ∣ ·),
          ∑ d ∈ (sqfreeIcc z).filter (fun d => r ∣ d ∧ d ∣ m), mob d =
          if m = r then mob r else 0 := by
        intro m hm
        have hm_sq : Squarefree m := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hm_le : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
        have hrm : r ∣ m := (Finset.mem_filter.mp hm).2
        have hdom : (sqfreeIcc z).filter (fun d => r ∣ d ∧ d ∣ m) =
            (m.divisors).filter (r ∣ ·) := by
          ext d
          simp only [Finset.mem_filter, sqfreeIcc, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hrd, hdm⟩; exact ⟨⟨hdm, hm_sq.ne_zero⟩, hrd⟩
          · rintro ⟨⟨hdm, _⟩, hrd⟩
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm_sq.ne_zero)
            have hd_le : d ≤ z := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_sq.ne_zero) hdm).trans hm_le
            exact ⟨⟨⟨hd_pos, hd_le⟩, hm_sq.squarefree_of_dvd hdm⟩, hrd, hdm⟩
        rw [hdom]
        -- Bijection with powerset of (m.primeFactors \ r.primeFactors)
        have hsub : r.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hrm hm_sq.ne_zero
        have hbij : ∑ d ∈ m.divisors.filter (r ∣ ·), mob d =
            ∑ S ∈ (m.primeFactors \ r.primeFactors).powerset, mob r * (-1 : ℝ) ^ S.card := by
          refine Finset.sum_bij (fun d _ => d.primeFactors \ r.primeFactors) ?_ ?_ ?_ ?_
          · intro d hd
            rw [Finset.mem_powerset]
            have hdm := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            exact Finset.sdiff_subset_sdiff (Nat.primeFactors_mono hdm hm_sq.ne_zero) subset_rfl
          · intro d1 hd1 d2 hd2 heq
            have hd1_sq : Squarefree d1 := hm_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
            have hd2_sq : Squarefree d2 := hm_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
            have hr1 : r.primeFactors ⊆ d1.primeFactors :=
              Nat.primeFactors_mono (Finset.mem_filter.mp hd1).2 hd1_sq.ne_zero
            have hr2 : r.primeFactors ⊆ d2.primeFactors :=
              Nat.primeFactors_mono (Finset.mem_filter.mp hd2).2 hd2_sq.ne_zero
            have hpf_eq : d1.primeFactors = d2.primeFactors := by
              rw [← Finset.sdiff_union_of_subset hr1, ← Finset.sdiff_union_of_subset hr2, heq]
            rw [squarefree_eq_prod_primeFactors hd1_sq, squarefree_eq_prod_primeFactors hd2_sq, hpf_eq]
          · intro S hS
            have hSsub := Finset.mem_powerset.mp hS
            set d := ∏ p ∈ S ∪ r.primeFactors, p
            have hsub_m : S ∪ r.primeFactors ⊆ m.primeFactors :=
              Finset.union_subset (hSsub.trans Finset.sdiff_subset) hsub
            have hd_dvd : d ∣ m := by
              rw [squarefree_eq_prod_primeFactors hm_sq]
              exact Finset.prod_dvd_prod_of_subset _ _ id hsub_m
            have hr_dvd : r ∣ d := by
              rw [squarefree_eq_prod_primeFactors hr_sq]
              exact Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_right
            have hd_sq : Squarefree d := hm_sq.squarefree_of_dvd hd_dvd
            have hd_pf : d.primeFactors = S ∪ r.primeFactors := by
              ext p
              simp only [Nat.mem_primeFactors]
              constructor
              · rintro ⟨hp', hpd, _⟩
                rcases (prime_dvd_finset_prod_iff hp' _ _).mp hpd with ⟨q, hq, hpq⟩
                have hq' := Nat.prime_of_mem_primeFactors (hsub_m hq)
                have : p = q := (hq'.eq_one_or_self_of_dvd p hpq).resolve_left hp'.ne_one
                exact this ▸ hq
              · intro hpU
                have hp' := Nat.prime_of_mem_primeFactors (hsub_m hpU)
                exact ⟨hp', Finset.dvd_prod_of_mem _ hpU, hd_sq.ne_zero⟩
            refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm_sq.ne_zero⟩, hr_dvd⟩, ?_⟩
            rw [hd_pf]
            ext p
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hpS | hpr, hnot⟩
              · exact hpS
              · exact absurd hpr hnot
            · intro hpS
              have := hSsub hpS
              exact ⟨Or.inl hpS, (Finset.mem_sdiff.mp this).2⟩
          · intro d hd
            have hd_sq : Squarefree d := hm_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            have hrd : r.primeFactors ⊆ d.primeFactors :=
              Nat.primeFactors_mono (Finset.mem_filter.mp hd).2 hd_sq.ne_zero
            simp only [mob]
            rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hrd]
        rw [hbij, ← Finset.mul_sum]
        have hpow_sum : ∑ S ∈ (m.primeFactors \ r.primeFactors).powerset, (-1 : ℝ) ^ S.card =
            ∏ _p ∈ m.primeFactors \ r.primeFactors, (1 + (-1 : ℝ)) := by
          rw [Finset.prod_one_add]
          apply Finset.sum_congr rfl
          intro S _; rw [Finset.prod_const]
        rw [hpow_sum]
        by_cases hmr : m = r
        · subst hmr
          simp
        · simp only [hmr, ↓reduceIte]
          have hne_empty : (m.primeFactors \ r.primeFactors).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hpf_eq : m.primeFactors = r.primeFactors := Finset.Subset.antisymm hemp hsub
            exact hmr (by rw [squarefree_eq_prod_primeFactors hm_sq, squarefree_eq_prod_primeFactors hr_sq, hpf_eq])
          rcases hne_empty with ⟨p, hp⟩
          rw [Finset.prod_eq_zero hp (by norm_num), mul_zero]
      rw [Finset.sum_congr rfl (fun m hm => by rw [hinner m hm])]
      have hsingle : ∑ m ∈ (sqfreeIcc z).filter (r ∣ ·),
          ((1 : ℝ) / (Nat.totient m : ℝ)) * (if m = r then mob r else 0) =
          mob r / (Nat.totient r : ℝ) := by
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]; ring
        · intro m _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩) hnot
      rw [hsingle]; ring
    -- Expand 1 / lcm(d1, d2) = (1 / (d1 * d2)) * ∑_{r ∣ d1, r ∣ d2} φ(r)
    have hlcm_eq : ∀ d1 ∈ sqfreeIcc z, ∀ d2 ∈ sqfreeIcc z,
        lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) =
        ∑ r ∈ sqfreeIcc z,
          if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0 := by
      intro d1 hd1 d2 hd2
      have hd1_pos : 0 < d1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1
      have hd2_pos : 0 < d2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
      have hd1_sq : Squarefree d1 := (Finset.mem_filter.mp hd1).2
      have hd1_le : d1 ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
      have hfilt : (sqfreeIcc z).filter (fun r => r ∣ d1 ∧ r ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext r
        simp only [Finset.mem_filter, sqfreeIcc, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left d2 hd1_pos)⟩
        · rintro ⟨⟨h1, h2⟩, _⟩
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h1 hd1_pos
          have hr_le : r ≤ z := (Nat.le_of_dvd hd1_pos h1).trans hd1_le
          exact ⟨⟨⟨hr_pos, hr_le⟩, hd1_sq.squarefree_of_dvd h1⟩, h1, h2⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt]
      have htot_sum : ∑ r ∈ (Nat.gcd d1 d2).divisors, (Nat.totient r : ℝ) = (Nat.gcd d1 d2 : ℝ) := by
        exact_mod_cast Nat.sum_totient (Nat.gcd d1 d2)
      have hmul : ∑ r ∈ (Nat.gcd d1 d2).divisors,
          (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) =
          (Nat.gcd d1 d2 : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) := by
        rw [← htot_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hmul]
      have hgl : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d1 d2
      have hlcm_pos : (0 : ℝ) < Nat.lcm d1 d2 := Nat.cast_pos.mpr (Nat.lcm_pos hd1_pos hd2_pos)
      have hd1_ne : (d1 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd1_pos)
      have hd2_ne : (d2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd2_pos)
      rw [div_eq_iff (ne_of_gt hlcm_pos)]
      calc lam d1 * lam d2
          = ((d1 : ℝ) * (d2 : ℝ)) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) := by field_simp
        _ = ((Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ)) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) := by rw [hgl]
        _ = (Nat.gcd d1 d2 : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) * (Nat.lcm d1 d2 : ℝ) := by ring
    calc ∑ d1 ∈ sqfreeIcc z, ∑ d2 ∈ sqfreeIcc z, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ)
        = ∑ d1 ∈ sqfreeIcc z, ∑ d2 ∈ sqfreeIcc z, ∑ r ∈ sqfreeIcc z,
            if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0 := by
          apply Finset.sum_congr rfl; intro d1 hd1
          apply Finset.sum_congr rfl; intro d2 hd2
          exact hlcm_eq d1 hd1 d2 hd2
      _ = ∑ r ∈ sqfreeIcc z, (Nat.totient r : ℝ) *
            (∑ d ∈ (sqfreeIcc z).filter (r ∣ ·), lam d / (d : ℝ)) ^ 2 := by
          trans ∑ r ∈ sqfreeIcc z, ∑ d1 ∈ sqfreeIcc z, ∑ d2 ∈ sqfreeIcc z,
              if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0
          · rw [Finset.sum_comm]
            trans ∑ d2 ∈ sqfreeIcc z, ∑ r ∈ sqfreeIcc z, ∑ d1 ∈ sqfreeIcc z,
                if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0
            · apply Finset.sum_congr rfl; intro d2 _; rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_comm]
          · apply Finset.sum_congr rfl
            intro r _
            rw [sq, Finset.mul_sum]
            have h1 : ∀ d1 ∈ sqfreeIcc z,
                ∑ d2 ∈ sqfreeIcc z,
                  (if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0) =
                if r ∣ d1 then (Nat.totient r : ℝ) * (lam d1 / (d1 : ℝ)) *
                  ∑ d2 ∈ (sqfreeIcc z).filter (r ∣ ·), lam d2 / (d2 : ℝ) else 0 := by
              intro d1 _
              by_cases h1d : r ∣ d1
              · simp only [h1d, true_and, ↓reduceIte, Finset.mul_sum]
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              · simp only [h1d, false_and, ↓reduceIte, Finset.sum_const_zero]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d1 _; ring
      _ = ∑ r ∈ sqfreeIcc z, (Nat.totient r : ℝ) * (mob r / (selbergG z * (Nat.totient r : ℝ))) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r hr; rw [hy r hr]
      _ = (1 / selbergG z ^ 2) * selbergG z := by
          rw [selbergG, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          have htot_ne : (Nat.totient r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr_pos))
          have hmob_sq : (mob r) ^ 2 = 1 := by simp [mob, ← pow_mul]
          have hG_ne : selbergG z ≠ 0 := ne_of_gt hG_pos
          field_simp; rw [hmob_sq]
      _ = 1 / selbergG z := by field_simp
  -- (d) Apply the Selberg upper bound to (A, A + L]
  have hind : ∀ d ∈ (Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d),
      (1 : ℝ) ≤ (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 := by
    intro d hd
    have hno := (Finset.mem_filter.mp hd).2
    have hfilt : (sqfreeIcc z).filter (· ∣ d) = {1} := by
      ext r
      simp only [Finset.mem_filter, sqfreeIcc, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hr1, hrz⟩, _⟩, hrd⟩
        by_contra hrne
        rcases Nat.exists_prime_and_dvd hrne with ⟨p, hp, hpr⟩
        have hple : p ≤ z := (Nat.le_of_dvd (by omega) hpr).trans hrz
        exact hno p hple hp (dvd_trans hpr hrd)
      · rintro rfl
        exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, one_dvd d⟩
    rw [hfilt, Finset.sum_singleton, hlam1]; norm_num
  have hcard_le : (((Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d)).card : ℝ) ≤
      ∑ d ∈ Finset.Ioc A (A + L), (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 := by
    calc (((Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d)).card : ℝ)
        = ∑ _d ∈ (Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ d ∈ (Finset.Ioc A (A + L)).filter (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d),
            (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 := Finset.sum_le_sum hind
      _ ≤ ∑ d ∈ Finset.Ioc A (A + L), (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- Expand the square and count multiples of lcm(r1, r2) in (A, A + L]
  have hmult_Ioc : ∀ D : ℕ, 0 < D →
      |(((Finset.Ioc A (A + L)).filter (D ∣ ·)).card : ℝ) - (L : ℝ) / (D : ℝ)| ≤ 1 := by
    intro D hD
    have hcard_eq : ((Finset.Ioc A (A + L)).filter (D ∣ ·)).card = (A + L) / D - A / D := by
      have hcount : ∀ N : ℕ, ((Finset.Icc 1 N).filter (D ∣ ·)).card = N / D := by
        intro N
        have hbij : ((Finset.Icc 1 N).filter (D ∣ ·)).card = (Finset.Icc 1 (N / D)).card := by
          refine Finset.card_bij (fun y _ => y / D) ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
            rcases hy.2 with ⟨k, rfl⟩
            have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hk; simp at hy; exact hk
            rw [Nat.mul_div_cancel_left k hD]
            exact ⟨hk1, (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hy.1.2)⟩
          · intro y1 hy1 y2 hy2 h
            simp only [Finset.mem_filter] at hy1 hy2
            rw [← Nat.mul_div_cancel' hy1.2, ← Nat.mul_div_cancel' hy2.2, h]
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            refine ⟨D * k, ?_, Nat.mul_div_cancel_left k hD⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨Nat.mul_pos hD hk.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD).mp hk.2⟩,
              dvd_mul_right D k⟩
        rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
      have hsplit : (Finset.Icc 1 (A + L)).filter (D ∣ ·) =
          (Finset.Icc 1 A).filter (D ∣ ·) ∪ (Finset.Ioc A (A + L)).filter (D ∣ ·) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          by_cases hA : x ≤ A
          · left; exact ⟨⟨h1, hA⟩, hd⟩
          · right; exact ⟨⟨by omega, h2⟩, hd⟩
        · rintro (⟨⟨h1, h2⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩)
          · exact ⟨⟨h1, by omega⟩, hd⟩
          · exact ⟨⟨by omega, h2⟩, hd⟩
      have hdisj : Disjoint ((Finset.Icc 1 A).filter (D ∣ ·)) ((Finset.Ioc A (A + L)).filter (D ∣ ·)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hsum := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj, hcount (A + L), hcount A] at hsum
      omega
    rw [hcard_eq]
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hle_div : A / D ≤ (A + L) / D := Nat.div_le_div_right (Nat.le_add_right A L)
    rw [Nat.cast_sub hle_div]
    have h1 : ((A + L) / D : ℕ) * D ≤ A + L := Nat.div_mul_le_self (A + L) D
    have h2 : A + L < ((A + L) / D + 1) * D := by rw [mul_comm]; exact Nat.lt_mul_div_succ (A + L) hD
    have h3 : (A / D : ℕ) * D ≤ A := Nat.div_mul_le_self A D
    have h4 : A < (A / D + 1) * D := by rw [mul_comm]; exact Nat.lt_mul_div_succ A hD
    have h1' : (((A + L) / D : ℕ) : ℝ) * D ≤ (A : ℝ) + L := by exact_mod_cast h1
    have h2' : (A : ℝ) + L < ((((A + L) / D : ℕ) : ℝ) + 1) * D := by exact_mod_cast h2
    have h3' : ((A / D : ℕ) : ℝ) * D ≤ (A : ℝ) := by exact_mod_cast h3
    have h4' : (A : ℝ) < (((A / D : ℕ) : ℝ) + 1) * D := by exact_mod_cast h4
    rw [abs_le]
    have hlow : (L : ℝ) / D - 1 ≤ (((A + L) / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ) := by
      have : (L : ℝ) / D ≤ (((A + L) / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hDpos]; nlinarith
      linarith
    have hhigh : (((A + L) / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ) - 1 ≤ (L : ℝ) / D := by
      rw [le_div_iff₀ hDpos]; nlinarith
    constructor <;> linarith
  have hexpand : ∑ d ∈ Finset.Ioc A (A + L), (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 =
      ∑ r1 ∈ sqfreeIcc z, ∑ r2 ∈ sqfreeIcc z,
        lam r1 * lam r2 * (((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) := by
    have hsq : ∀ d ∈ Finset.Ioc A (A + L),
        (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 =
        ∑ r1 ∈ sqfreeIcc z, ∑ r2 ∈ sqfreeIcc z,
          if Nat.lcm r1 r2 ∣ d then lam r1 * lam r2 else 0 := by
      intro d _
      rw [sq, Finset.sum_mul_sum]
      have h1 : ∀ r1 ∈ sqfreeIcc z,
          ∑ r2 ∈ sqfreeIcc z, (if Nat.lcm r1 r2 ∣ d then lam r1 * lam r2 else 0) =
          if r1 ∣ d then ∑ r2 ∈ (sqfreeIcc z).filter (· ∣ d), lam r1 * lam r2 else 0 := by
        intro r1 _
        by_cases h1d : r1 ∣ d
        · simp only [h1d, ↓reduceIte, Nat.lcm_dvd_iff, true_and]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        · simp only [h1d, ↓reduceIte, Nat.lcm_dvd_iff, false_and, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r2 _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_bound : ∑ d ∈ Finset.Ioc A (A + L), (∑ r ∈ (sqfreeIcc z).filter (· ∣ d), lam r) ^ 2 ≤
      (L : ℝ) / selbergG z + (z : ℝ) ^ 2 := by
    rw [hexpand]
    have hdiff_le :
        ∑ r1 ∈ sqfreeIcc z, ∑ r2 ∈ sqfreeIcc z,
          lam r1 * lam r2 * (((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
        (L : ℝ) * ∑ r1 ∈ sqfreeIcc z, ∑ r2 ∈ sqfreeIcc z, lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ) ≤
        (z : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h1 : ∀ r1 ∈ sqfreeIcc z,
          (∑ r2 ∈ sqfreeIcc z, lam r1 * lam r2 * (((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ)) -
          (L : ℝ) * (∑ r2 ∈ sqfreeIcc z, lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) ≤
          ((sqfreeIcc z).card : ℝ) := by
        intro r1 hr1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc ∑ r2 ∈ sqfreeIcc z,
              (lam r1 * lam r2 * (((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
               (L : ℝ) * (lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)))
            ≤ ∑ _r2 ∈ sqfreeIcc z, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro r2 hr2
              have hr1_pos : 0 < r1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr1).1).1
              have hr2_pos : 0 < r2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr2).1).1
              have hfact : lam r1 * lam r2 * (((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                  (L : ℝ) * (lam r1 * lam r2 / (Nat.lcm r1 r2 : ℝ)) =
                  (lam r1 * lam r2) * ((((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                    (L : ℝ) / (Nat.lcm r1 r2 : ℝ)) := by ring
              rw [hfact]
              calc (lam r1 * lam r2) * ((((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                      (L : ℝ) / (Nat.lcm r1 r2 : ℝ))
                  ≤ |(lam r1 * lam r2) * ((((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                      (L : ℝ) / (Nat.lcm r1 r2 : ℝ))| := le_abs_self _
                _ = |lam r1| * |lam r2| * |(((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                      (L : ℝ) / (Nat.lcm r1 r2 : ℝ)| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 1 * 1 := by
                    have ha1 := hlam_abs r1 hr1
                    have ha2 := hlam_abs r2 hr2
                    have ha3 := hmult_Ioc (Nat.lcm r1 r2) (Nat.lcm_pos hr1_pos hr2_pos)
                    have h12 : |lam r1| * |lam r2| ≤ 1 := by nlinarith [abs_nonneg (lam r1), abs_nonneg (lam r2)]
                    nlinarith [abs_nonneg ((((Finset.Ioc A (A + L)).filter (Nat.lcm r1 r2 ∣ ·)).card : ℝ) -
                      (L : ℝ) / (Nat.lcm r1 r2 : ℝ))]
                _ = 1 := by norm_num
          _ = ((sqfreeIcc z).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le_z : ((sqfreeIcc z).card : ℝ) ≤ (z : ℝ) := by
        have h : (sqfreeIcc z).card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h
        exact_mod_cast h
      calc ∑ r1 ∈ sqfreeIcc z, _
          ≤ ∑ _r1 ∈ sqfreeIcc z, ((sqfreeIcc z).card : ℝ) := Finset.sum_le_sum h1
        _ = ((sqfreeIcc z).card : ℝ) * ((sqfreeIcc z).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul hcard_le_z hcard_le_z (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (z : ℝ) ^ 2 := by ring
    rw [hquad] at hdiff_le
    linarith [show (L : ℝ) * (1 / selbergG z) = (L : ℝ) / selbergG z by ring]
  have hdiv_le : (L : ℝ) / selbergG z ≤ (L : ℝ) / Real.log (z : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg L) hlogz_pos hG_ge
  linarith

/-! ### Section 5: Elementary product, harmonic convolution, and three-regime bounds -/

/-- Elementary Mertens-type upper bound `∏_{p ≤ z} (1 - 1/p) ≤ 1 / log z` for `z ≥ 2`,
deduced from `log_le_selbergG`. -/
private lemma prod_one_sub_inv_prime_le_inv_log (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / Real.log (z : ℝ) := by
  set P := (Finset.Icc 1 z).filter Nat.Prime
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hG_ge : Real.log (z : ℝ) ≤ selbergG z := log_le_selbergG z (by omega)
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  have hinv_eq : (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ =
      ∏ p ∈ P, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp'.one_le]; simp
    rw [hp_cast]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
    ring
  have hG_le : selbergG z ≤ ∏ p ∈ P, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_one_add]
    unfold selbergG
    let φ : ℕ → Finset ℕ := fun r => r.primeFactors
    have hmaps : ∀ r ∈ sqfreeIcc z, φ r ∈ P.powerset := by
      intro r hr
      rw [Finset.mem_powerset]
      intro p hp
      have hr_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos, (Nat.le_of_dvd hr_mem.1 hpd).trans hr_mem.2⟩, hp'⟩
    have hinj : Set.InjOn φ (sqfreeIcc z : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp hr1).2
      have h2 := (Finset.mem_filter.mp hr2).2
      dsimp only [φ] at heq
      rw [squarefree_eq_prod_primeFactors h1, squarefree_eq_prod_primeFactors h2, heq]
    have hval : ∀ r ∈ sqfreeIcc z,
        (1 : ℝ) / (Nat.totient r : ℝ) = ∏ p ∈ φ r, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      intro r hr
      have hr_sq := (Finset.mem_filter.mp hr).2
      rw [totient_eq_prod_sub_one_of_squarefree hr_sq, Nat.cast_prod,
        Finset.prod_div_distrib, Finset.prod_const_one]
    calc ∑ r ∈ sqfreeIcc z, (1 : ℝ) / (Nat.totient r : ℝ)
        = ∑ r ∈ sqfreeIcc z, ∏ p ∈ φ r, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := Finset.sum_congr rfl hval
      _ = ∑ S ∈ (sqfreeIcc z).image φ, ∏ p ∈ S, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
          (Finset.sum_image (f := fun S => ∏ p ∈ S, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro S hS
            rcases Finset.mem_image.mp hS with ⟨r, hr, rfl⟩
            exact hmaps r hr
          · intro S _ _
            apply Finset.prod_nonneg
            intro p _
            positivity
  have hlog_le_inv : Real.log (z : ℝ) ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [hinv_eq]; exact hG_ge.trans hG_le
  rw [le_div_iff₀ hlogz_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_le_inv (le_of_lt hprod_pos)
  rw [mul_inv_cancel₀ (ne_of_gt hprod_pos)] at hmul
  linarith

/-- Harmonic-like convolution bound:
`∑_{j = T}^J 1 / (j * (J - j + 1)) ≤ 2 * (log (T + 1) + 1) / (T + 1)` for `1 ≤ T ≤ J`. -/
private lemma dyadic_harmonic_conv_le (T J : ℕ) (hT : 1 ≤ T) (hTJ : T ≤ J) :
    ∑ j ∈ Finset.Icc T J, (1 : ℝ) / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) ≤
      2 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) := by
  have hharm_le : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [Finset.Icc_self]
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hm1' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
          rw [Real.log_div (ne_of_gt hm0) (ne_of_gt hm1')] at h1
          have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          linarith
        linarith [ih hm1]
  have hJ1_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
  have hsplit : ∀ j ∈ Finset.Icc T J,
      (1 : ℝ) / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) =
        (1 / ((J + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / (((J - j + 1 : ℕ) : ℝ))) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjJ := (Finset.mem_Icc.mp hj).2
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hrem_pos : (0 : ℝ) < ((J - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nat : (j : ℝ) + ((J - j + 1 : ℕ) : ℝ) = ((J + 1 : ℕ) : ℝ) := by
      have : j + (J - j + 1) = J + 1 := by omega
      exact_mod_cast this
    field_simp [ne_of_gt hj_pos, ne_of_gt hrem_pos, ne_of_gt hJ1_pos]
    linarith
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum1 : ∑ j ∈ Finset.Icc T J, (1 : ℝ) / (j : ℝ) ≤ Real.log ((J + 1 : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (hharm_le (J + 1) (by omega))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro k _ _; positivity
  have hsum2 : ∑ j ∈ Finset.Icc T J, (1 : ℝ) / (((J - j + 1 : ℕ) : ℝ)) ≤
      Real.log ((J + 1 : ℕ) : ℝ) + 1 := by
    have hbij : ∑ j ∈ Finset.Icc T J, (1 : ℝ) / (((J - j + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (J + 1 - T), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_bij (fun j _ => J - j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro k hk; refine ⟨J + 1 - k, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩
        simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j _; rfl
    rw [hbij]
    refine le_trans ?_ (hharm_le (J + 1) (by omega))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k _ _; positivity
  have hmono : (Real.log ((J + 1 : ℕ) : ℝ) + 1) / ((J + 1 : ℕ) : ℝ) ≤
      (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) := by
    have ha_ge1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ T + 1 by omega)
    have ha_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by linarith
    have hab : ((T + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (show T + 1 ≤ J + 1 by omega)
    rw [div_le_div_iff₀ hJ1_pos ha_pos]
    have hlog_div : Real.log (((J + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) ≤
        ((J + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hJ1_pos ha_pos)
    rw [Real.log_div (ne_of_gt hJ1_pos) (ne_of_gt ha_pos)] at hlog_div
    have hmul : ((T + 1 : ℕ) : ℝ) * (Real.log ((J + 1 : ℕ) : ℝ) - Real.log ((T + 1 : ℕ) : ℝ)) ≤
        ((J + 1 : ℕ) : ℝ) - ((T + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_div (le_of_lt ha_pos)
      have h2 : ((T + 1 : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) - 1) =
          ((J + 1 : ℕ) : ℝ) - ((T + 1 : ℕ) : ℝ) := by field_simp
      linarith
    have hloga_nn : 0 ≤ Real.log ((T + 1 : ℕ) : ℝ) := Real.log_nonneg ha_ge1
    nlinarith
  calc (1 / ((J + 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.Icc T J, (1 : ℝ) / (j : ℝ) +
         ∑ j ∈ Finset.Icc T J, (1 : ℝ) / (((J - j + 1 : ℕ) : ℝ)))
      ≤ (1 / ((J + 1 : ℕ) : ℝ)) * (2 * (Real.log ((J + 1 : ℕ) : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((Real.log ((J + 1 : ℕ) : ℝ) + 1) / ((J + 1 : ℕ) : ℝ)) := by ring
    _ ≤ 2 * ((Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = 2 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) := by ring

/-- Elementary numerical bounds: `1 / 3 ≤ Real.log (7 / 5)` and `Real.log (10 / 7) ≤ 37 / 100`. -/
private lemma log_seven_fifths_ge : (1 / 3 : ℝ) ≤ Real.log (7 / 5 : ℝ) := by
  have h1 : Real.exp 1 < (7 / 5 : ℝ) ^ (3 : ℕ) := by
    have he := Real.exp_one_lt_d9
    norm_num at he ⊢
    linarith
  have h2 : (1 : ℝ) < Real.log ((7 / 5 : ℝ) ^ (3 : ℕ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((7 / 5 : ℝ) ^ (3 : ℕ)) := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

private lemma log_ten_sevenths_le : Real.log (10 / 7 : ℝ) ≤ 37 / 100 := by
  have h1 : (10 / 7 : ℝ) ≤ Real.exp (37 / 100 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 37 / 100 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  calc Real.log (10 / 7 : ℝ)
      ≤ Real.log (Real.exp (37 / 100 : ℝ)) := Real.log_le_log (by norm_num) h1
    _ = 37 / 100 := Real.log_exp _

/-- Elementary bound `(log x + 1) / x ≤ 4 * x ^ (-2/3)` for `x ≥ 1`. -/
private lemma log_add_one_div_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x + 1) / x ≤ 4 * x ^ (-2 / 3 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log x ≤ 3 * x ^ (1 / 3 : ℝ) := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 3 : ℝ))
    rw [Real.log_rpow hx_pos] at hle
    linarith
  have h2 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hnum : Real.log x + 1 ≤ 4 * x ^ (1 / 3 : ℝ) := by linarith
  calc (Real.log x + 1) / x
      ≤ (4 * x ^ (1 / 3 : ℝ)) / x := div_le_div_of_nonneg_right hnum (le_of_lt hx_pos)
    _ = 4 * (x ^ (1 / 3 : ℝ) / x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 4 * x ^ ((1 / 3 : ℝ) - 1) := by rw [Real.rpow_sub hx_pos]
    _ = 4 * x ^ (-2 / 3 : ℝ) := by norm_num

/-- Regime 1 (`H1`): integers `x ∈ [1, b)` with at least `K` prime factors `≤ m₀`. -/
private lemma card_H1_le (m0 K b : ℕ) (hm0 : 3 ≤ m0) :
    (((Finset.Ico 1 b).filter (fun x =>
        K ≤ (((Finset.Icc 1 m0).filter Nat.Prime).filter (· ∣ x)).card)).card : ℝ) ≤
      ((7 / 5 : ℝ) ^ (- (K : ℤ)) * Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40))) * (b : ℝ) +
        (7 / 5 : ℝ) ^ (- (K : ℤ)) * (7 / 5 : ℝ) ^ ((Finset.Icc 1 m0).filter Nat.Prime).card := by
  set P := (Finset.Icc 1 m0).filter Nat.Prime
  set H1 := (Finset.Ico 1 b).filter (fun x => K ≤ (P.filter (· ∣ x)).card)
  have h75_pos : (0 : ℝ) < 7 / 5 := by norm_num
  have h75_ge1 : (1 : ℝ) ≤ 7 / 5 := by norm_num
  have hpow_pos : (0 : ℝ) < (7 / 5 : ℝ) ^ (K : ℕ) := by positivity
  -- For each x ∈ H1, (7/5)^K ≤ ∏ p ∈ P, (1 + (2/5) * [p ∣ x])
  have hmarkov : (7 / 5 : ℝ) ^ K * (H1.card : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 (b - 1), ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) := by
    have hterm : ∀ x ∈ H1, (7 / 5 : ℝ) ^ K ≤
        ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) := by
      intro x hx
      have hK_le : K ≤ (P.filter (· ∣ x)).card := (Finset.mem_filter.mp hx).2
      have hprod_eq : ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) =
          (7 / 5 : ℝ) ^ (P.filter (· ∣ x)).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not P (· ∣ x)]
        have h1 : ∏ p ∈ P.filter (· ∣ x), (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) =
            (7 / 5 : ℝ) ^ (P.filter (· ∣ x)).card := by
          have : ∀ p ∈ P.filter (· ∣ x), (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) = 7 / 5 := by
            intro p hp
            simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]; norm_num
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have h2 : ∏ p ∈ P.filter (fun p => ¬ p ∣ x), (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) = 1 := by
          apply Finset.prod_eq_one
          intro p hp
          simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]; norm_num
        rw [h1, h2, mul_one]
      rw [hprod_eq]
      exact pow_le_pow_right₀ h75_ge1 hK_le
    calc (7 / 5 : ℝ) ^ K * (H1.card : ℝ)
        = ∑ _x ∈ H1, (7 / 5 : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ H1, ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
      _ ≤ ∑ x ∈ Finset.Icc 1 (b - 1), ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            have hxIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
            exact Finset.mem_Icc.mpr ⟨hxIco.1, by omega⟩
          · intro x _ _
            apply Finset.prod_nonneg
            intro p _; split_ifs <;> norm_num
  have happrox := sum_prod_one_add_dvd_approx P (fun p hp => (Finset.mem_filter.mp hp).2) (2 / 5 : ℝ) (b - 1)
  have hsum_le : ∑ x ∈ Finset.Icc 1 (b - 1), ∏ p ∈ P, (1 + (2 / 5 : ℝ) * if p ∣ x then (1 : ℝ) else 0) ≤
      (b : ℝ) * ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) + (7 / 5 : ℝ) ^ P.card := by
    have habs := (abs_le.mp happrox).2
    have h1 : (1 + |(2 / 5 : ℝ)|) = 7 / 5 := by norm_num
    rw [h1] at habs
    have hb_le : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
    have hprod_nn : 0 ≤ ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) := by
      apply Finset.prod_nonneg; intro p _; positivity
    have hmul : ((b - 1 : ℕ) : ℝ) * ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) ≤
        (b : ℝ) * ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right hb_le hprod_nn
    linarith
  have hprod_le : ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) ≤
      Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40)) := by
    have h1 : ∏ p ∈ P, (1 + (2 / 5 : ℝ) / (p : ℝ)) ≤ Real.exp (∑ p ∈ P, (2 / 5 : ℝ) / (p : ℝ)) := by
      rw [Real.exp_sum]
      apply finset_prod_le_prod_real
      · intro p _; positivity
      · intro p _; linarith [Real.add_one_le_exp ((2 / 5 : ℝ) / (p : ℝ))]
    have hmert := (abs_le.mp (mertens_second m0 hm0)).2
    have h2 : ∑ p ∈ P, (2 / 5 : ℝ) / (p : ℝ) ≤ (2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40) := by
      have hfac : ∑ p ∈ P, (2 / 5 : ℝ) / (p : ℝ) = (2 / 5 : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      rw [hfac]; linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hcomb : (7 / 5 : ℝ) ^ K * (H1.card : ℝ) ≤
      (b : ℝ) * Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40)) + (7 / 5 : ℝ) ^ P.card := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg b)
    linarith
  have hinv := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (7 / 5 : ℝ) ^ (-(K : ℤ)) by positivity)
  have hcancel : (7 / 5 : ℝ) ^ (-(K : ℤ)) * ((7 / 5 : ℝ) ^ K * (H1.card : ℝ)) = (H1.card : ℝ) := by
    rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (ne_of_gt hpow_pos), one_mul]
  rw [hcancel] at hinv
  linarith

open Classical in
/-- Regime 2 (`H2`): integers `x ∈ [1, b)` with a divisor `d ∈ (n, n * 2^T]` and `< K` prime factors `≤ n * 2^T`. -/
private lemma card_H2_le (n T K b : ℕ) (hn : 3 ≤ n) :
    (((Finset.Ico 1 b).filter (fun x =>
        (∃ d ∈ Finset.Ioc n (n * 2 ^ T), d ∣ x) ∧
        (((Finset.Icc 1 (n * 2 ^ T)).filter Nat.Prime).filter (· ∣ x)).card < K)).card : ℝ) ≤
      ((10 / 7 : ℝ) ^ K * Real.exp (-(3 / 10 : ℝ) * (Real.log (Real.log (n : ℝ)) - 40)) *
        (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ))) * (b : ℝ) +
        (10 / 7 : ℝ) ^ K * ((n * 2 ^ T : ℕ) : ℝ) * (13 / 10 : ℝ) ^ ((Finset.Icc 1 (n * 2 ^ T)).filter Nat.Prime).card := by
  set m0 := n * 2 ^ T
  set P0 := (Finset.Icc 1 m0).filter Nat.Prime
  set H2 := (Finset.Ico 1 b).filter (fun x =>
      (∃ d ∈ Finset.Ioc n m0, d ∣ x) ∧ (P0.filter (· ∣ x)).card < K)
  have hm0_ge_n : n ≤ m0 := Nat.le_mul_of_pos_right n (pow_pos (by norm_num) T)
  have hm0_ge3 : 3 ≤ m0 := le_trans hn hm0_ge_n
  have hmu_pos : (0 : ℝ) < 7 / 10 := by norm_num
  have hmu_le1 : (7 / 10 : ℝ) ≤ 1 := by norm_num
  have hpow_inv : (7 / 10 : ℝ) ^ K * (10 / 7 : ℝ) ^ K = 1 := by
    rw [← mul_pow]; norm_num
  -- Bound for each fixed d ∈ Ioc n m0
  have hper_d : ∀ d ∈ Finset.Ioc n m0,
      ((H2.filter (d ∣ ·)).card : ℝ) ≤
        (10 / 7 : ℝ) ^ K * (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * (multWeight d / (d : ℝ)) * (b : ℝ) +
        (10 / 7 : ℝ) ^ K * (13 / 10 : ℝ) ^ P0.card := by
    intro d hd
    have hd_gt : n < d := (Finset.mem_Ioc.mp hd).1
    have hd_le : d ≤ m0 := (Finset.mem_Ioc.mp hd).2
    have hd_pos : 0 < d := by omega
    have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    set Pd := P0.filter (fun p => ¬ p ∣ d)
    have hpf_sub : d.primeFactors ⊆ P0 := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos, (Nat.le_of_dvd hd_pos hpd).trans hd_le⟩, hp'⟩
    have hP0_part : P0.filter (· ∣ d) = d.primeFactors := by
      ext p
      simp only [Finset.mem_filter, P0, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_, hp'⟩, hpd⟩
        exact ⟨hp', hpd, by omega⟩
      · rintro ⟨hp', hpd, _⟩
        exact ⟨⟨⟨hp'.pos, (Nat.le_of_dvd hd_pos hpd).trans hd_le⟩, hp'⟩, hpd⟩
    -- For each x = d * y ∈ H2.filter (d ∣ ·), (7/10)^K ≤ (7/10)^|d.primeFactors| * ∏ p ∈ Pd, (1 - (3/10)*[p ∣ y])
    have hmarkov_d : (7 / 10 : ℝ) ^ K * ((H2.filter (d ∣ ·)).card : ℝ) ≤
        (7 / 10 : ℝ) ^ d.primeFactors.card *
          ∑ y ∈ Finset.Icc 1 ((b - 1) / d), ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) := by
      -- Inject x ∈ H2.filter (d ∣ ·) into Icc 1 ((b - 1) / d) via y = x / d
      let Yset := (H2.filter (d ∣ ·)).image (fun x => x / d)
      have hcard_Y : Yset.card = (H2.filter (d ∣ ·)).card := by
        apply Finset.card_image_of_injOn
        intro x1 hx1 x2 hx2 h
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        dsimp only at h
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]
      rw [← hcard_Y]
      have hY_sub : Yset ⊆ Finset.Icc 1 ((b - 1) / d) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hdx := (Finset.mem_filter.mp hx).2
        have hxIco := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hy_pos : 1 ≤ x / d := by
          rcases hdx with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k hd_pos]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hxIco
          · exact hk
        exact Finset.mem_Icc.mpr ⟨hy_pos, Nat.div_le_div_right (by omega)⟩
      have hterm_y : ∀ y ∈ Yset,
          (7 / 10 : ℝ) ^ K ≤
            (7 / 10 : ℝ) ^ d.primeFactors.card *
              ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hdx := (Finset.mem_filter.mp hx).2
        have hK_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
        have hxy : x = d * (x / d) := (Nat.mul_div_cancel' hdx).symm
        have hprod_y : ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ x / d then (1 : ℝ) else 0) =
            (7 / 10 : ℝ) ^ (Pd.filter (· ∣ x / d)).card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Pd (· ∣ x / d)]
          have h1 : ∏ p ∈ Pd.filter (· ∣ x / d), (1 + (-3 / 10 : ℝ) * if p ∣ x / d then (1 : ℝ) else 0) =
              (7 / 10 : ℝ) ^ (Pd.filter (· ∣ x / d)).card := by
            have : ∀ p ∈ Pd.filter (· ∣ x / d), (1 + (-3 / 10 : ℝ) * if p ∣ x / d then (1 : ℝ) else 0) = 7 / 10 := by
              intro p hp; simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]; norm_num
            rw [Finset.prod_congr rfl this, Finset.prod_const]
          have h2 : ∏ p ∈ Pd.filter (fun p => ¬ p ∣ x / d), (1 + (-3 / 10 : ℝ) * if p ∣ x / d then (1 : ℝ) else 0) = 1 := by
            apply Finset.prod_eq_one
            intro p hp; simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte]; norm_num
          rw [h1, h2, mul_one]
        rw [hprod_y, ← pow_add]
        have hcard_eq : d.primeFactors.card + (Pd.filter (· ∣ x / d)).card = (P0.filter (· ∣ x)).card := by
          have hunion : d.primeFactors ∪ Pd.filter (· ∣ x / d) = P0.filter (· ∣ x) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_filter, Pd]
            constructor
            · rintro (hpd | ⟨⟨hp0, _⟩, hpy⟩)
              · exact ⟨hpf_sub hpd, dvd_trans (Nat.dvd_of_mem_primeFactors hpd) hdx⟩
              · exact ⟨hp0, by rw [hxy]; exact dvd_mul_of_dvd_right hpy d⟩
            · rintro ⟨hp0, hpx⟩
              by_cases hpd : p ∣ d
              · left; exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp0).2, hpd, by omega⟩
              · right
                have hp' := (Finset.mem_filter.mp hp0).2
                rw [hxy] at hpx
                exact ⟨⟨hp0, hpd⟩, (hp'.dvd_mul.mp hpx).resolve_left hpd⟩
          have hdisj : Disjoint d.primeFactors (Pd.filter (· ∣ x / d)) := by
            rw [Finset.disjoint_left]
            intro p hpd hpy
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpy).1).2 (Nat.dvd_of_mem_primeFactors hpd)
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rw [hcard_eq]
        exact pow_le_pow_of_le_one (le_of_lt hmu_pos) hmu_le1 (le_of_lt hK_lt)
      calc (7 / 10 : ℝ) ^ K * (Yset.card : ℝ)
          = ∑ _y ∈ Yset, (7 / 10 : ℝ) ^ K := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Yset, (7 / 10 : ℝ) ^ d.primeFactors.card *
              ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) := Finset.sum_le_sum hterm_y
        _ = (7 / 10 : ℝ) ^ d.primeFactors.card *
              ∑ y ∈ Yset, ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
        _ ≤ (7 / 10 : ℝ) ^ d.primeFactors.card *
              ∑ y ∈ Finset.Icc 1 ((b - 1) / d), ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg hY_sub
            intro y _ _
            apply Finset.prod_nonneg
            intro p _; split_ifs <;> norm_num
    have happrox := sum_prod_one_add_dvd_approx Pd (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      (-3 / 10 : ℝ) ((b - 1) / d)
    have hsum_le : ∑ y ∈ Finset.Icc 1 ((b - 1) / d),
          ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) * if p ∣ y then (1 : ℝ) else 0) ≤
        ((b : ℝ) / (d : ℝ)) * ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ)) + (13 / 10 : ℝ) ^ P0.card := by
      have habs := (abs_le.mp happrox).2
      have h1 : (1 + |(-3 / 10 : ℝ)|) = 13 / 10 := by norm_num
      rw [h1] at habs
      have hsub_eq : ∏ p ∈ Pd, (1 + (-3 / 10 : ℝ) / (p : ℝ)) = ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ)) := by
        apply Finset.prod_congr rfl; intro p _; ring
      rw [hsub_eq] at habs
      have hdiv_le : (((b - 1) / d : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos_real]
        have : (b - 1) / d * d ≤ b := (Nat.div_mul_le_self (b - 1) d).trans (Nat.sub_le b 1)
        exact_mod_cast this
      have hprod_nn : 0 ≤ ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      have hcard_Pd : Pd.card ≤ P0.card := Finset.card_filter_le _ _
      have hpow_Pd : (13 / 10 : ℝ) ^ Pd.card ≤ (13 / 10 : ℝ) ^ P0.card :=
        pow_le_pow_right₀ (by norm_num) hcard_Pd
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hprod_nn
      linarith
    -- Algebraic identity: (7/10)^|d.primeFactors| * ∏_{p ∈ Pd} (1 - (3/10)/p) = (∏_{p ∈ P0} (1 - (3/10)/p)) * multWeight d
    have hprod_id : (7 / 10 : ℝ) ^ d.primeFactors.card * ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ)) =
        (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * multWeight d := by
      have hsplitP0 : ∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ)) =
          (∏ p ∈ d.primeFactors, (1 - (3 / 10 : ℝ) / (p : ℝ))) *
          (∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ))) := by
        rw [← hP0_part]
        exact (Finset.prod_filter_mul_prod_filter_not P0 (· ∣ d) _).symm
      rw [hsplitP0]
      unfold multWeight
      rw [Finset.prod_div_distrib, Finset.prod_const]
      have hden_ne : ∏ p ∈ d.primeFactors, (1 - (3 / 10 : ℝ) / (p : ℝ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      rw [mul_comm (∏ p ∈ d.primeFactors, _), mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]
    have hmu_d_le1 : (7 / 10 : ℝ) ^ d.primeFactors.card ≤ 1 := pow_le_one₀ (le_of_lt hmu_pos) hmu_le1
    have hcomb_d : (7 / 10 : ℝ) ^ K * ((H2.filter (d ∣ ·)).card : ℝ) ≤
        (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * (multWeight d / (d : ℝ)) * (b : ℝ) +
        (13 / 10 : ℝ) ^ P0.card := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (7 / 10 : ℝ) ^ d.primeFactors.card by positivity)
      have h2 : (7 / 10 : ℝ) ^ d.primeFactors.card *
          (((b : ℝ) / (d : ℝ)) * ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ)) + (13 / 10 : ℝ) ^ P0.card) =
          ((7 / 10 : ℝ) ^ d.primeFactors.card * ∏ p ∈ Pd, (1 - (3 / 10 : ℝ) / (p : ℝ))) * ((b : ℝ) / (d : ℝ)) +
          (7 / 10 : ℝ) ^ d.primeFactors.card * (13 / 10 : ℝ) ^ P0.card := by ring
      rw [h2, hprod_id] at h1
      have h3 : (7 / 10 : ℝ) ^ d.primeFactors.card * (13 / 10 : ℝ) ^ P0.card ≤ (13 / 10 : ℝ) ^ P0.card := by
        have := mul_le_mul_of_nonneg_right hmu_d_le1 (show 0 ≤ (13 / 10 : ℝ) ^ P0.card by positivity)
        linarith
      have h4 : (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * multWeight d * ((b : ℝ) / (d : ℝ)) =
          (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * (multWeight d / (d : ℝ)) * (b : ℝ) := by ring
      linarith
    have hinv := mul_le_mul_of_nonneg_left hcomb_d (show 0 ≤ (10 / 7 : ℝ) ^ K by positivity)
    have hcancel : (10 / 7 : ℝ) ^ K * ((7 / 10 : ℝ) ^ K * ((H2.filter (d ∣ ·)).card : ℝ)) =
        ((H2.filter (d ∣ ·)).card : ℝ) := by
      rw [← mul_assoc, mul_comm ((10 / 7 : ℝ) ^ K), hpow_inv, one_mul]
    rw [hcancel] at hinv
    linarith
  -- Sum over d ∈ Ioc n m0
  have hcover : (H2.card : ℝ) ≤ ∑ d ∈ Finset.Ioc n m0, ((H2.filter (d ∣ ·)).card : ℝ) := by
    have hnat : H2.card ≤ ∑ d ∈ Finset.Ioc n m0, (H2.filter (d ∣ ·)).card := by
      calc H2.card
          ≤ ((Finset.Ioc n m0).biUnion (fun d => H2.filter (d ∣ ·))).card := by
            apply Finset.card_le_card
            intro x hx
            rcases (Finset.mem_filter.mp hx).2.1 with ⟨d, hd, hdx⟩
            exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hx, hdx⟩⟩
        _ ≤ ∑ d ∈ Finset.Ioc n m0, (H2.filter (d ∣ ·)).card := Finset.card_biUnion_le
    exact_mod_cast hnat
  -- Bound ∏_{p ∈ P0} (1 - (3/10)/p) ≤ exp (-(3/10) * (log(log n) - 40))
  have hprod_P0_le : ∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ)) ≤
      Real.exp (-(3 / 10 : ℝ) * (Real.log (Real.log (n : ℝ)) - 40)) := by
    have h1 : ∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ)) ≤
        Real.exp (∑ p ∈ P0, (-(3 / 10 : ℝ) / (p : ℝ))) := by
      rw [Real.exp_sum]
      apply finset_prod_le_prod_real
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      · intro p _
        have h1 := Real.add_one_le_exp (-(3 / 10 : ℝ) / (p : ℝ))
        have h2 : 1 - (3 / 10 : ℝ) / (p : ℝ) = -(3 / 10 : ℝ) / (p : ℝ) + 1 := by ring
        linarith
    have hmert := (abs_le.mp (mertens_second m0 hm0_ge3)).1
    have hll_mono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (m0 : ℝ)) := by
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact Real.log_le_log hlogn_pos (Real.log_le_log (by positivity) (by exact_mod_cast hm0_ge_n))
    have h2 : ∑ p ∈ P0, (-(3 / 10 : ℝ) / (p : ℝ)) ≤
        -(3 / 10 : ℝ) * (Real.log (Real.log (n : ℝ)) - 40) := by
      have hfac : ∑ p ∈ P0, (-(3 / 10 : ℝ) / (p : ℝ)) =
          -(3 / 10 : ℝ) * ∑ p ∈ P0, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      rw [hfac]; linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  -- Dyadic sum bound: ∑_{d ∈ Ioc n m0} multWeight d / d ≤ 2 * (2 + 8 * exp 36) * T * (log n)^(-3/10)
  have hdyadic : ∑ d ∈ Finset.Ioc n m0, multWeight d / (d : ℝ) ≤
      2 * (2 + 8 * Real.exp 36) * (T : ℝ) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ) := by
    have hpart_all : ∀ k : ℕ, ∑ d ∈ Finset.Ioc n (n * 2 ^ k), multWeight d / (d : ℝ) =
        ∑ r ∈ Finset.range k, ∑ d ∈ Finset.Ioc (n * 2 ^ r) (n * 2 ^ (r + 1)), multWeight d / (d : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hsplit : Finset.Ioc n (n * 2 ^ (k + 1)) =
            Finset.Ioc n (n * 2 ^ k) ∪ Finset.Ioc (n * 2 ^ k) (n * 2 ^ (k + 1)) := by
          ext d; simp only [Finset.mem_union, Finset.mem_Ioc]
          have h1 : n ≤ n * 2 ^ k := Nat.le_mul_of_pos_right n (pow_pos (by norm_num) k)
          have h2 : n * 2 ^ k ≤ n * 2 ^ (k + 1) :=
            Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
          omega
        have hdisj : Disjoint (Finset.Ioc n (n * 2 ^ k)) (Finset.Ioc (n * 2 ^ k) (n * 2 ^ (k + 1))) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj, ih]
    rw [show m0 = n * 2 ^ T from rfl, hpart_all T]
    have hblock : ∀ r ∈ Finset.range T,
        ∑ d ∈ Finset.Ioc (n * 2 ^ r) (n * 2 ^ (r + 1)), multWeight d / (d : ℝ) ≤
          2 * (2 + 8 * Real.exp 36) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ) := by
      intro r _
      set A := n * 2 ^ r
      set B := n * 2 ^ (r + 1)
      have hA_pos : (0 : ℝ) < A := by positivity
      have hB_ge3 : 3 ≤ B := le_trans hn (Nat.le_mul_of_pos_right n (pow_pos (by norm_num) (r + 1)))
      have hB_eq : (B : ℝ) = 2 * (A : ℝ) := by
        simp only [A, B, pow_succ]; push_cast; ring
      have hhr := halberstam_richert_bound B hB_ge3
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hlog_mono : (Real.log (B : ℝ)) ^ (-3 / 10 : ℝ) ≤ (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ) := by
        have hle : Real.log (n : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right n (pow_pos (by norm_num) (r + 1)))
        exact Real.rpow_le_rpow_of_nonpos hlogn_pos hle (by norm_num)
      calc ∑ d ∈ Finset.Ioc A B, multWeight d / (d : ℝ)
          ≤ ∑ d ∈ Finset.Ioc A B, multWeight d / (A : ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd_gt : (A : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
            exact div_le_div_of_nonneg_left (multWeight_nonneg d) hA_pos (le_of_lt hd_gt)
        _ = (∑ d ∈ Finset.Ioc A B, multWeight d) / (A : ℝ) := by rw [Finset.sum_div]
        _ ≤ (∑ d ∈ Finset.Icc 1 B, multWeight d) / (A : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hA_pos)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega
            · intro d _ _; exact multWeight_nonneg d
        _ ≤ ((2 + 8 * Real.exp 36) * (B : ℝ) * (Real.log (B : ℝ)) ^ (-3 / 10 : ℝ)) / (A : ℝ) :=
            div_le_div_of_nonneg_right hhr (le_of_lt hA_pos)
        _ = 2 * (2 + 8 * Real.exp 36) * (Real.log (B : ℝ)) ^ (-3 / 10 : ℝ) := by
            rw [hB_eq]; field_simp [ne_of_gt hA_pos]
        _ ≤ 2 * (2 + 8 * Real.exp 36) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ) := by
            apply mul_le_mul_of_nonneg_left hlog_mono (by positivity)
    calc ∑ r ∈ Finset.range T, ∑ d ∈ Finset.Ioc (n * 2 ^ r) (n * 2 ^ (r + 1)), multWeight d / (d : ℝ)
        ≤ ∑ _r ∈ Finset.range T, (2 * (2 + 8 * Real.exp 36) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ)) :=
          Finset.sum_le_sum hblock
      _ = (T : ℝ) * (2 * (2 + 8 * Real.exp 36) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * (2 + 8 * Real.exp 36) * (T : ℝ) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ) := by ring
  have hcard_Ioc : ((Finset.Ioc n m0).card : ℝ) ≤ (m0 : ℝ) := by
    have : (Finset.Ioc n m0).card ≤ m0 := by rw [Nat.card_Ioc]; omega
    exact_mod_cast this
  have hsum_d := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_d
  have hmain_fac : ∑ d ∈ Finset.Ioc n m0,
        (10 / 7 : ℝ) ^ K * (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) * (multWeight d / (d : ℝ)) * (b : ℝ) =
      (10 / 7 : ℝ) ^ K * (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) *
        (∑ d ∈ Finset.Ioc n m0, multWeight d / (d : ℝ)) * (b : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hmain_fac] at hsum_d
  have hprod_nn : 0 ≤ ∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (3 / 10 : ℝ) / (p : ℝ) ≤ (3 / 10 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  have hsum_mw_nn : 0 ≤ ∑ d ∈ Finset.Ioc n m0, multWeight d / (d : ℝ) :=
    Finset.sum_nonneg (fun d _ => div_nonneg (multWeight_nonneg d) (Nat.cast_nonneg d))
  have h1 : (10 / 7 : ℝ) ^ K * (∏ p ∈ P0, (1 - (3 / 10 : ℝ) / (p : ℝ))) *
        (∑ d ∈ Finset.Ioc n m0, multWeight d / (d : ℝ)) * (b : ℝ) ≤
      ((10 / 7 : ℝ) ^ K * Real.exp (-(3 / 10 : ℝ) * (Real.log (Real.log (n : ℝ)) - 40)) *
        (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ))) * (b : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg b)
    apply mul_le_mul _ hdyadic hsum_mw_nn (by positivity)
    exact mul_le_mul_of_nonneg_left hprod_P0_le (by positivity)
  have h2 : ((Finset.Ioc n m0).card : ℝ) * ((10 / 7 : ℝ) ^ K * (13 / 10 : ℝ) ^ P0.card) ≤
      (10 / 7 : ℝ) ^ K * (m0 : ℝ) * (13 / 10 : ℝ) ^ P0.card := by
    have := mul_le_mul_of_nonneg_right hcard_Ioc (show 0 ≤ (10 / 7 : ℝ) ^ K * (13 / 10 : ℝ) ^ P0.card by positivity)
    linarith
  have hfin : (H2.card : ℝ) ≤
      ((10 / 7 : ℝ) ^ K * Real.exp (-(3 / 10 : ℝ) * (Real.log (Real.log (n : ℝ)) - 40)) *
        (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * (Real.log (n : ℝ)) ^ (-3 / 10 : ℝ))) * (b : ℝ) +
      (10 / 7 : ℝ) ^ K * (m0 : ℝ) * (13 / 10 : ℝ) ^ P0.card := by linarith
  convert hfin using 2
  congr 1; ext x; simp [H2, m0, P0]

open Classical in
/-- Regime 3 (`E2`): integers `x ∈ exactlyOneDivisorIn n m ∩ [1, b)` whose unique divisor
in `(n, m)` lies in `(n * 2^T, m)`. -/
private lemma card_E2_le (n m T b : ℕ) (hn : 3 ≤ n) (hT : 10 ≤ T) (hm : n * 2 ^ T + 1 < m) :
    (((Finset.Ico 1 b).filter (fun x =>
        x ∈ Erdos692.exactlyOneDivisorIn n m ∧
        ∃ d ∈ Finset.Ioo (n * 2 ^ T) m, d ∣ x)).card : ℝ) ≤
      (108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) * (b : ℝ) +
        ((m : ℝ) * (2 : ℝ) ^ m) := by
  set m0 := n * 2 ^ T
  set E2 := (Finset.Ico 1 b).filter (fun x =>
      x ∈ Erdos692.exactlyOneDivisorIn n m ∧ ∃ d ∈ Finset.Ioo m0 m, d ∣ x)
  set Dgood := (Finset.Ioo m0 m).filter (fun d => ∀ p : ℕ, Nat.Prime p → p ∣ d → d ≤ n * p)
  -- Every x ∈ E2 is divisible by some d ∈ Dgood
  have hcover : (E2.card : ℝ) ≤ ∑ d ∈ Dgood, ((E2.filter (d ∣ ·)).card : ℝ) := by
    have hnat : E2.card ≤ ∑ d ∈ Dgood, (E2.filter (d ∣ ·)).card := by
      calc E2.card
          ≤ (Dgood.biUnion (fun d => E2.filter (d ∣ ·))).card := by
            apply Finset.card_le_card
            intro x hx
            have hx_mem := (Finset.mem_filter.mp hx).2
            rcases hx_mem.2 with ⟨d, hd_Ioo, hdx⟩
            have hd_good : d ∈ Dgood := by
              refine Finset.mem_filter.mpr ⟨hd_Ioo, fun p hp hpd => ?_⟩
              by_contra hlt
              push Not at hlt
              have hd_Ioo' := Finset.mem_Ioo.mp hd_Ioo
              have hdp_gt : n < d / p := by
                have hmul : p * n < d := by rw [mul_comm]; exact hlt
                exact (Nat.lt_div_iff_mul_lt' hpd n).mpr hmul
              have hdp_lt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
              have hdp_dvd : d / p ∣ x := dvd_trans (Nat.div_dvd_of_dvd hpd) hdx
              have hsub : ({d / p, d} : Set ℕ) ⊆ {d' ∈ Set.Ioo n m | d' ∣ x} := by
                intro u hu
                rcases hu with rfl | rfl
                · exact ⟨⟨hdp_gt, lt_trans hdp_lt hd_Ioo'.2⟩, hdp_dvd⟩
                · have hm0_ge : n ≤ m0 := Nat.le_mul_of_pos_right n (pow_pos (by norm_num) T)
                  exact ⟨⟨lt_of_le_of_lt hm0_ge hd_Ioo'.1, hd_Ioo'.2⟩, hdx⟩
              have hfin : {d' ∈ Set.Ioo n m | d' ∣ x}.Finite :=
                (Set.finite_Ioo n m).subset (fun _ h => h.1)
              have hcard2 : ({d / p, d} : Set ℕ).ncard = 2 := Set.ncard_pair (ne_of_lt hdp_lt)
              have hle := Set.ncard_le_ncard hsub hfin
              have hcard1 : {d' ∈ Set.Ioo n m | d' ∣ x}.ncard = 1 := hx_mem.1
              omega
            exact Finset.mem_biUnion.mpr ⟨d, hd_good, Finset.mem_filter.mpr ⟨hx, hdx⟩⟩
        _ ≤ ∑ d ∈ Dgood, (E2.filter (d ∣ ·)).card := Finset.card_biUnion_le
    exact_mod_cast hnat
  -- For each d ∈ Dgood, bound #(E2.filter (d ∣ ·))
  have hper_d : ∀ d ∈ Dgood,
      ((E2.filter (d ∣ ·)).card : ℝ) ≤
        ((b : ℝ) / (d : ℝ)) *
          (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) +
        (2 : ℝ) ^ m := by
    intro d hd
    have hd_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := by omega
    have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    set Qd := (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime
    let Yset := (E2.filter (d ∣ ·)).image (fun x => x / d)
    have hcard_Y : Yset.card = (E2.filter (d ∣ ·)).card := by
      apply Finset.card_image_of_injOn
      intro x1 hx1 x2 hx2 h
      dsimp only at h
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx1).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hx2).2, h]
    have hY_sub : Yset ⊆ Finset.Icc 1 ((b - 1) / d) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hdx := (Finset.mem_filter.mp hx).2
      have hxIco := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hy_pos : 1 ≤ x / d := by
        rcases hdx with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hd_pos]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hxIco
        · exact hk
      exact Finset.mem_Icc.mpr ⟨hy_pos, Nat.div_le_div_right (by omega)⟩
    have hY_sieved : ∀ y ∈ Yset, ∀ q ∈ Qd, ¬ q ∣ y := by
      intro y hy q hq hqy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hdx := (Finset.mem_filter.mp hx).2
      have hx1 : {d' ∈ Set.Ioo n m | d' ∣ x}.ncard = 1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
      have hq' := (Finset.mem_filter.mp hq).2
      have hq_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      have hdq_lt : d * q < m := by
        have h1 : d * q ≤ d * ((m - 1) / d) := Nat.mul_le_mul_left d hq_le
        have h2 : d * ((m - 1) / d) ≤ m - 1 := Nat.mul_div_le (m - 1) d
        omega
      have hd_lt_dq : d < d * q := lt_mul_of_one_lt_right hd_pos hq'.one_lt
      have hdq_dvd : d * q ∣ x := by
        rcases hqy with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        calc x = d * (x / d) := (Nat.mul_div_cancel' hdx).symm
          _ = d * (q * r) := by rw [hr]
          _ = d * q * r := (mul_assoc d q r).symm
      have hm0_ge : n ≤ m0 := Nat.le_mul_of_pos_right n (pow_pos (by norm_num) T)
      have hsub : ({d, d * q} : Set ℕ) ⊆ {d' ∈ Set.Ioo n m | d' ∣ x} := by
        intro u hu
        rcases hu with rfl | rfl
        · exact ⟨⟨lt_of_le_of_lt hm0_ge hd_Ioo.1, hd_Ioo.2⟩, hdx⟩
        · exact ⟨⟨lt_trans (lt_of_le_of_lt hm0_ge hd_Ioo.1) hd_lt_dq, hdq_lt⟩, hdq_dvd⟩
      have hfin : {d' ∈ Set.Ioo n m | d' ∣ x}.Finite :=
        (Set.finite_Ioo n m).subset (fun _ h => h.1)
      have hcard2 : ({d, d * q} : Set ℕ).ncard = 2 := Set.ncard_pair (ne_of_lt hd_lt_dq)
      have hle := Set.ncard_le_ncard hsub hfin
      omega
    have hY_le_sum : (Yset.card : ℝ) ≤
        ∑ y ∈ Finset.Icc 1 ((b - 1) / d), ∏ q ∈ Qd, (1 + (-1 : ℝ) * if q ∣ y then (1 : ℝ) else 0) := by
      calc (Yset.card : ℝ)
          = ∑ _y ∈ Yset, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ y ∈ Yset, ∏ q ∈ Qd, (1 + (-1 : ℝ) * if q ∣ y then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro y hy
            symm
            apply Finset.prod_eq_one
            intro q hq
            simp only [hY_sieved y hy q hq, ↓reduceIte]; norm_num
        _ ≤ ∑ y ∈ Finset.Icc 1 ((b - 1) / d), ∏ q ∈ Qd, (1 + (-1 : ℝ) * if q ∣ y then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hY_sub
            intro y _ _
            apply Finset.prod_nonneg
            intro q _; split_ifs <;> norm_num
    have happrox := sum_prod_one_add_dvd_approx Qd (fun q hq => (Finset.mem_filter.mp hq).2) (-1 : ℝ) ((b - 1) / d)
    have habs := (abs_le.mp happrox).2
    have h1 : (1 + |(-1 : ℝ)|) = 2 := by norm_num
    rw [h1] at habs
    have hsub_eq : ∏ q ∈ Qd, (1 + (-1 : ℝ) / (q : ℝ)) = ∏ q ∈ Qd, (1 - (1 : ℝ) / (q : ℝ)) := by
      apply Finset.prod_congr rfl; intro q _; ring
    rw [hsub_eq] at habs
    have hdiv_le : (((b - 1) / d : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos_real]
      have : (b - 1) / d * d ≤ b := (Nat.div_mul_le_self (b - 1) d).trans (Nat.sub_le b 1)
      exact_mod_cast this
    have hprod_nn : 0 ≤ ∏ q ∈ Qd, (1 - (1 : ℝ) / (q : ℝ)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
      linarith
    have hcard_Qd : Qd.card ≤ m := by
      calc Qd.card ≤ (Finset.Icc 1 ((m - 1) / d)).card := Finset.card_filter_le _ _
        _ = (m - 1) / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ m - 1 := Nat.div_le_self (m - 1) d
        _ ≤ m := Nat.sub_le m 1
    have hpow_le : (2 : ℝ) ^ Qd.card ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hcard_Qd
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hprod_nn
    rw [← hcard_Y]
    linarith
  -- Dyadic partition of Dgood over j ∈ Icc T J where J = Nat.log 2 ((m - 1) / n)
  set J := Nat.log 2 ((m - 1) / n)
  have hTJ : T ≤ J := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hJ_low : n * 2 ^ J ≤ m - 1 := by
    have h1 : 2 ^ J ≤ (m - 1) / n := Nat.pow_log_le_self 2 (by
      have : 2 ^ T ≤ (m - 1) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      have : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by norm_num)
      omega)
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp h1
  have hJ_high : m - 1 < n * 2 ^ (J + 1) := by
    have h1 : (m - 1) / n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((m - 1) / n)
    have h2 : (m - 1) / n + 1 ≤ 2 ^ (J + 1) := h1
    have h3 : m - 1 < n * ((m - 1) / n + 1) := Nat.lt_mul_div_succ (m - 1) (by omega)
    exact lt_of_lt_of_le h3 (Nat.mul_le_mul_left n h2)
  have hDgood_sub : Dgood ⊆ (Finset.Icc T J).biUnion (fun j =>
      Dgood.filter (fun d => d ∈ Finset.Ioc (n * 2 ^ j) (n * 2 ^ (j + 1)))) := by
    intro d hd
    have hd_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hd).1
    have hd_le_m1 : d ≤ m - 1 := by omega
    set j := Nat.log 2 ((d - 1) / n)
    have hj_ge_T : T ≤ j := by
      apply Nat.le_log_of_pow_le (by norm_num)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hj_le_J : j ≤ J := Nat.log_mono_right (Nat.div_le_div_right (by omega))
    have hd_gt : n * 2 ^ j < d := by
      have h1 : 2 ^ j ≤ (d - 1) / n := Nat.pow_log_le_self 2 (by
        have : 2 ^ T ≤ (d - 1) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
        have : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by norm_num)
        omega)
      have h2 : n * 2 ^ j ≤ d - 1 := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp h1
      omega
    have hd_le : d ≤ n * 2 ^ (j + 1) := by
      have h1 : (d - 1) / n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((d - 1) / n)
      have h2 : d - 1 < n * ((d - 1) / n + 1) := Nat.lt_mul_div_succ (d - 1) (by omega)
      have h3 : n * ((d - 1) / n + 1) ≤ n * 2 ^ (j + 1) := Nat.mul_le_mul_left n h1
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_ge_T, hj_le_J⟩,
      Finset.mem_filter.mpr ⟨hd, Finset.mem_Ioc.mpr ⟨hd_gt, hd_le⟩⟩⟩
  -- Bound the main sum over Dgood by dyadic blocks
  have hmain_sum : ∑ d ∈ Dgood, (1 / (d : ℝ)) *
        (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) ≤
      108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) := by
    have hblock_le : ∀ j ∈ Finset.Icc T J,
        ∑ d ∈ Dgood.filter (fun d => d ∈ Finset.Ioc (n * 2 ^ j) (n * 2 ^ (j + 1))),
          (1 / (d : ℝ)) * (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) ≤
          54 / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) := by
      intro j hj
      have hj_ge : 10 ≤ j := le_trans hT (Finset.mem_Icc.mp hj).1
      have hj_le : j ≤ J := (Finset.mem_Icc.mp hj).2
      set Bj := Dgood.filter (fun d => d ∈ Finset.Ioc (n * 2 ^ j) (n * 2 ^ (j + 1)))
      -- Bound product factor uniformly for d ∈ Bj by 6 / (J - j + 1)
      have hq_unif : ∀ d ∈ Bj,
          ∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) ≤
            6 / (((J - j + 1 : ℕ) : ℝ)) := by
        intro d hd
        have hd_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).2
        by_cases hgap : j + 2 ≤ J
        · set zq := 2 ^ (J - j - 1)
          have hzq_ge2 : 2 ≤ zq := by
            have : 1 ≤ J - j - 1 := by omega
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (J - j - 1) := Nat.pow_le_pow_right (by norm_num) this
          have hzq_le : zq ≤ (m - 1) / d := by
            refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
            calc zq * d ≤ 2 ^ (J - j - 1) * (n * 2 ^ (j + 1)) := Nat.mul_le_mul_left _ hd_Ioc.2
              _ = n * (2 ^ (J - j - 1) * 2 ^ (j + 1)) := by ring
              _ = n * 2 ^ J := by rw [← pow_add, show J - j - 1 + (j + 1) = J by omega]
              _ ≤ m - 1 := hJ_low
          have hsub_q : (Finset.Icc 1 zq).filter Nat.Prime ⊆ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime := by
            intro q hq; simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢; exact ⟨⟨hq.1.1, hq.1.2.trans hzq_le⟩, hq.2⟩
          have hprod_mono : ∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) ≤
              ∏ q ∈ (Finset.Icc 1 zq).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) := by
            rw [← Finset.prod_sdiff hsub_q]
            have hle1 : ∏ q ∈ ((Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime \ (Finset.Icc 1 zq).filter Nat.Prime),
                (1 - (1 : ℝ) / (q : ℝ)) ≤ 1 := by
              have := finset_prod_le_prod_real
                ((Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime \ (Finset.Icc 1 zq).filter Nat.Prime)
                (fun q => 1 - (1 : ℝ) / (q : ℝ)) (fun _ => 1)
                (fun q hq => by
                  have hq' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
                  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq'.two_le
                  have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
                  linarith)
                (fun q _ => by
                  have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
                  linarith)
              simpa using this
            have hnn : 0 ≤ ∏ q ∈ (Finset.Icc 1 zq).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) := by
              apply Finset.prod_nonneg; intro q hq
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
              linarith
            calc (∏ q ∈ ((Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime \ (Finset.Icc 1 zq).filter Nat.Prime),
                    (1 - (1 : ℝ) / (q : ℝ))) *
                  (∏ q ∈ (Finset.Icc 1 zq).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
                ≤ 1 * ∏ q ∈ (Finset.Icc 1 zq).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) :=
                  mul_le_mul_of_nonneg_right hle1 hnn
              _ = ∏ q ∈ (Finset.Icc 1 zq).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) := one_mul _
          have hinvlog := prod_one_sub_inv_prime_le_inv_log zq hzq_ge2
          have hlog_zq : ((J - j + 1 : ℕ) : ℝ) / 6 ≤ Real.log (zq : ℝ) := by
            have hcast : (zq : ℝ) = (2 : ℝ) ^ (J - j - 1) := by simp [zq]
            rw [hcast, Real.log_pow]
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hnat3 : J - j + 1 ≤ 3 * (J - j - 1) := by omega
            have hreal3 : ((J - j + 1 : ℕ) : ℝ) ≤ 3 * ((J - j - 1 : ℕ) : ℝ) := by exact_mod_cast hnat3
            nlinarith
          have hdiv_le : 1 / Real.log (zq : ℝ) ≤ 6 / (((J - j + 1 : ℕ) : ℝ)) := by
            have hpos1 : (0 : ℝ) < ((J - j + 1 : ℕ) : ℝ) / 6 := by positivity
            have hpos2 : 0 < Real.log (zq : ℝ) := lt_of_lt_of_le hpos1 hlog_zq
            rw [div_le_div_iff₀ hpos2 (by positivity)]
            linarith
          exact (hprod_mono.trans hinvlog).trans hdiv_le
        · have hprod_le1 : ∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) ≤ 1 := by
            have := finset_prod_le_prod_real ((Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime)
              (fun q => 1 - (1 : ℝ) / (q : ℝ)) (fun _ => 1)
              (fun q hq => by
                have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
                have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
                linarith)
              (fun q _ => by
                have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
                linarith)
            simpa using this
          have hle2 : ((J - j + 1 : ℕ) : ℝ) ≤ 6 := by
            have : J - j + 1 ≤ 6 := by omega
            exact_mod_cast this
          have hge1 : (1 : ℝ) ≤ 6 / (((J - j + 1 : ℕ) : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          exact hprod_le1.trans hge1
      -- Bound #Bj via selberg_sieve_interval with z = 2^(j / 3)
      set z := 2 ^ (j / 3)
      have hz_ge2 : 2 ≤ z := by
        have : 1 ≤ j / 3 := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j / 3) := Nat.pow_le_pow_right (by norm_num) this
      have hBj_sub : Bj ⊆ (Finset.Ioc (n * 2 ^ j) (n * 2 ^ j + n * 2 ^ j)).filter
          (fun d => ∀ p ≤ z, Nat.Prime p → ¬ p ∣ d) := by
        intro d hd
        have hd_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
        have hd_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hd_Ioc.1, by
          have : n * 2 ^ (j + 1) = n * 2 ^ j + n * 2 ^ j := by rw [pow_succ]; ring
          omega⟩, fun p hpz hp hpd => ?_⟩
        have hle := hd_good p hp hpd
        have hz_le : z ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self j 3)
        have hnp_le : n * p ≤ n * 2 ^ j := Nat.mul_le_mul_left n (hpz.trans hz_le)
        omega
      have hsieve := selberg_sieve_interval (n * 2 ^ j) (n * 2 ^ j) z hz_ge2
      have hBj_card : (Bj.card : ℝ) ≤ 9 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
        have hcard_le : (Bj.card : ℝ) ≤ ((n * 2 ^ j : ℕ) : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2 :=
          le_trans (by exact_mod_cast Finset.card_le_card hBj_sub) hsieve
        have hlogz_ge : (j : ℝ) / 8 ≤ Real.log (z : ℝ) := by
          have hcast : (z : ℝ) = (2 : ℝ) ^ (j / 3) := by simp [z]
          rw [hcast, Real.log_pow]
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hnat4 : j ≤ 4 * (j / 3) := by omega
          have hreal4 : (j : ℝ) ≤ 4 * ((j / 3 : ℕ) : ℝ) := by exact_mod_cast hnat4
          nlinarith
        have hterm1 : ((n * 2 ^ j : ℕ) : ℝ) / Real.log (z : ℝ) ≤ 8 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
          have hpos1 : (0 : ℝ) < (j : ℝ) / 8 := by positivity
          have hpos2 : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hpos1 hlogz_ge
          calc ((n * 2 ^ j : ℕ) : ℝ) / Real.log (z : ℝ)
              ≤ ((n * 2 ^ j : ℕ) : ℝ) / ((j : ℝ) / 8) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hlogz_ge
            _ = 8 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
        have hterm2 : (z : ℝ) ^ 2 ≤ ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have haux : ∀ k : ℕ, 3 ≤ k → 3 * k + 2 ≤ 2 ^ (k + 1) := by
            intro k hk
            induction k with
            | zero => omega
            | succ r ih =>
              by_cases hr : r < 3
              · have : r = 2 := by omega
                subst this; norm_num
              · have ih' := ih (by omega)
                have h2r : 3 ≤ 2 ^ (r + 1) := by
                  calc 3 ≤ 2 ^ 2 := by norm_num
                    _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                rw [pow_succ]
                omega
          have hj_le_pow : j ≤ 2 ^ (j / 3 + 1) := by
            have h1 : j ≤ 3 * (j / 3) + 2 := by omega
            exact h1.trans (haux (j / 3) (by omega))
          have hnat : z ^ 2 * j ≤ n * 2 ^ j := by
            calc z ^ 2 * j = 2 ^ (2 * (j / 3)) * j := by simp only [z, ← pow_mul, mul_comm 2]
              _ ≤ 2 ^ (2 * (j / 3)) * 2 ^ (j / 3 + 1) := Nat.mul_le_mul_left _ hj_le_pow
              _ = 2 ^ (3 * (j / 3) + 1) := by rw [← pow_add]; congr 1; omega
              _ = 2 * 2 ^ (3 * (j / 3)) := by rw [pow_succ, mul_comm]
              _ ≤ n * 2 ^ j := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast hnat
        have hsum9 : 8 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) + ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) =
            9 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
        linarith
      -- Combine for block j
      have hA_pos : (0 : ℝ) < ((n * 2 ^ j : ℕ) : ℝ) := by positivity
      calc ∑ d ∈ Bj, (1 / (d : ℝ)) *
              (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
          ≤ ∑ _d ∈ Bj, (1 / ((n * 2 ^ j : ℕ) : ℝ)) * (6 / (((J - j + 1 : ℕ) : ℝ))) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd_gt : ((n * 2 ^ j : ℕ) : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).2).1
            have hinv : 1 / (d : ℝ) ≤ 1 / ((n * 2 ^ j : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hA_pos (le_of_lt hd_gt)
            have hq_nn : 0 ≤ ∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)) := by
              apply Finset.prod_nonneg; intro q hq
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
              linarith
            exact mul_le_mul hinv (hq_unif d hd) hq_nn (by positivity)
        _ = (Bj.card : ℝ) * ((1 / ((n * 2 ^ j : ℕ) : ℝ)) * (6 / (((J - j + 1 : ℕ) : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * ((n * 2 ^ j : ℕ) : ℝ) / (j : ℝ)) * ((1 / ((n * 2 ^ j : ℕ) : ℝ)) * (6 / (((J - j + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right hBj_card (by positivity)
        _ = 54 / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) := by
            field_simp [ne_of_gt hA_pos]; ring
    calc ∑ d ∈ Dgood, (1 / (d : ℝ)) *
            (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))
        ≤ ∑ d ∈ (Finset.Icc T J).biUnion (fun j => Dgood.filter (fun d => d ∈ Finset.Ioc (n * 2 ^ j) (n * 2 ^ (j + 1)))),
            (1 / (d : ℝ)) * (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hDgood_sub
          intro d _ _
          apply mul_nonneg (by positivity)
          apply Finset.prod_nonneg; intro q hq
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq2
          linarith
      _ = ∑ j ∈ Finset.Icc T J, ∑ d ∈ Dgood.filter (fun d => d ∈ Finset.Ioc (n * 2 ^ j) (n * 2 ^ (j + 1))),
            (1 / (d : ℝ)) * (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) := by
          apply Finset.sum_biUnion
          intro j1 _ j2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro d h1 h2
          have h1' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).2
          have h2' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : n * 2 ^ (j1 + 1) ≤ n * 2 ^ j2 :=
              Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) hlt)
            omega
          · have : n * 2 ^ (j2 + 1) ≤ n * 2 ^ j1 :=
              Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) hgt)
            omega
      _ ≤ ∑ j ∈ Finset.Icc T J, 54 / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hblock_le
      _ = 54 * ∑ j ∈ Finset.Icc T J, (1 : ℝ) / ((j : ℝ) * (((J - j + 1 : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 54 * (2 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (dyadic_harmonic_conv_le T J (by omega) hTJ) (by norm_num)
      _ = 108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) := by ring
  have hsum_d := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_d
  have hrew : ∑ d ∈ Dgood, ((b : ℝ) / (d : ℝ)) *
        (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ))) =
      (∑ d ∈ Dgood, (1 / (d : ℝ)) *
        (∏ q ∈ (Finset.Icc 1 ((m - 1) / d)).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ)))) * (b : ℝ) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _; ring
  rw [hrew] at hsum_d
  have hcard_Dgood : (Dgood.card : ℝ) ≤ (m : ℝ) := by
    have : Dgood.card ≤ m := by
      calc Dgood.card ≤ (Finset.Ioo m0 m).card := Finset.card_filter_le _ _
        _ = m - m0 - 1 := Nat.card_Ioo m0 m
        _ ≤ m := by omega
    exact_mod_cast this
  have h1 := mul_le_mul_of_nonneg_right hmain_sum (Nat.cast_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right hcard_Dgood (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity)
  have hfin : (E2.card : ℝ) ≤
      (108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) * (b : ℝ) + (m : ℝ) * (2 : ℝ) ^ m := by
    linarith
  convert hfin using 2
  congr 1; ext x; simp [E2, m0]

end Erdos692Proof

/-! ### Section 6: Main Theorem -/

namespace Erdos692

theorem erdos_692.variants.erdos_upper_bound :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ m, δ n m ≤ C / Real.log n ^ c := by
  intro δ hδ
  refine ⟨1 / 50, by norm_num,
    (7 / 5 : ℝ) * Real.exp (82 / 5) + 2 * (2 + 8 * Real.exp 36) * Real.exp 12 + 432,
    by positivity, ?_⟩
  -- Choose n sufficiently large so that Real.log n ≥ 10^34
  have hev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ (34 : ℕ) ≤ Real.log (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop ((10 : ℝ) ^ (34 : ℕ))
  filter_upwards [hev, Filter.eventually_ge_atTop 3] with n hL_big hn3
  intro m
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge1 : (1 : ℝ) ≤ L := le_trans (by norm_num) hL_big
  have hL_pos : 0 < L := by linarith
  have hC_pos : 0 < (7 / 5 : ℝ) * Real.exp (82 / 5) + 2 * (2 + 8 * Real.exp 36) * Real.exp 12 + 432 := by
    positivity
  -- Trivial case: m ≤ n + 1 implies exactlyOneDivisorIn n m = ∅, hence δ n m = 0
  by_cases hm_small : m ≤ n + 1
  · have hemp : exactlyOneDivisorIn n m = ∅ := by
      ext x
      simp only [exactlyOneDivisorIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hIoo : Set.Ioo n m = ∅ := by
        ext d; simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]; omega
      have : {d ∈ Set.Ioo n m | d ∣ x} = ∅ := by rw [hIoo]; simp
      rw [this, Set.ncard_empty]
      norm_num
    have hδ0 : δ n m ≤ 0 := by
      apply Erdos692Proof.density_le_of_eventually_card_le (hδ n m) (R := 0)
      intro b _
      rw [hemp, Set.empty_inter, Set.ncard_empty]
      simp
    exact le_trans hδ0 (div_nonneg (le_of_lt hC_pos) (le_of_lt (Real.rpow_pos_of_pos hL_pos _)))
  -- Main case: m ≥ n + 2
  push Not at hm_small
  set T : ℕ := Nat.floor (L ^ (3 / 100 : ℝ))
  set K : ℕ := Nat.floor ((7 / 5 : ℝ) * Real.log L)
  set m0 : ℕ := n * 2 ^ T
  have hL3100_ge10 : (10 : ℝ) ≤ L ^ (3 / 100 : ℝ) := by
    have h1 : ((10 : ℝ) ^ (34 : ℕ)) ^ (3 / 100 : ℝ) ≤ L ^ (3 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL_big (by norm_num)
    have h2 : (10 : ℝ) ≤ ((10 : ℝ) ^ (34 : ℕ)) ^ (3 / 100 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 34, ← Real.rpow_mul (by norm_num)]
      have h3 : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ ((34 : ℝ) * (3 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h3
    exact h2.trans h1
  have hT_ge10 : 10 ≤ T := Nat.le_floor hL3100_ge10
  have hT_le : (T : ℝ) ≤ L ^ (3 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hT1_gt : L ^ (3 / 100 : ℝ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm0_ge3 : 3 ≤ m0 := le_trans hn3 (Nat.le_mul_of_pos_right n (pow_pos (by norm_num) T))
  -- Upper bound on log(log m0) ≤ log L + 1
  have hllm0_le : Real.log (Real.log (m0 : ℝ)) ≤ Real.log L + 1 := by
    have hlogm0 : Real.log (m0 : ℝ) ≤ 2 * L := by
      have hm0_cast : (m0 : ℝ) = (n : ℝ) * (2 : ℝ) ^ T := by simp [m0]
      rw [hm0_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hL3100_le : L ^ (3 / 100 : ℝ) ≤ L := by
        have := Real.rpow_le_rpow_of_exponent_le hL_ge1 (show (3 / 100 : ℝ) ≤ 1 by norm_num)
        simpa using this
      nlinarith
    have hlogm0_pos : 0 < Real.log (m0 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m0 by omega))
    calc Real.log (Real.log (m0 : ℝ))
        ≤ Real.log (2 * L) := Real.log_le_log hlogm0_pos hlogm0
      _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) (ne_of_gt hL_pos)
      _ ≤ 1 + Real.log L := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ = Real.log L + 1 := by ring
  -- Bound alpha1 (H1 coefficient) ≤ (7/5) * exp (82/5) * L^(-1/50)
  have halpha1 : (7 / 5 : ℝ) ^ (-(K : ℤ)) * Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40)) ≤
      (7 / 5 : ℝ) * Real.exp (82 / 5) * L ^ (-1 / 50 : ℝ) := by
    have hK_gt : (7 / 5 : ℝ) * Real.log L - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((7 / 5 : ℝ) * Real.log L)
      linarith
    have h75_pow : (7 / 5 : ℝ) ^ (-(K : ℤ)) ≤ (7 / 5 : ℝ) * L ^ (-(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ)) := by
      rw [← Real.rpow_intCast (7 / 5 : ℝ) (-(K : ℤ))]
      have h1 : (7 / 5 : ℝ) ^ ((-(K : ℤ) : ℤ) : ℝ) ≤ (7 / 5 : ℝ) ^ (1 - (7 / 5 : ℝ) * Real.log L) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      have h2 : (7 / 5 : ℝ) ^ (1 - (7 / 5 : ℝ) * Real.log L) =
          (7 / 5 : ℝ) * L ^ (-(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 5),
          Real.rpow_def_of_pos hL_pos]
        congr 2; ring
      linarith
    have hexp_m0 : Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40)) ≤
        Real.exp (82 / 5) * L ^ (2 / 5 : ℝ) := by
      calc Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40))
          ≤ Real.exp ((2 / 5 : ℝ) * ((Real.log L + 1) + 40)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (82 / 5) * Real.exp (Real.log L * (2 / 5 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (82 / 5) * L ^ (2 / 5 : ℝ) := by rw [Real.rpow_def_of_pos hL_pos]
    have hexp_comb : -(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ) + 2 / 5 ≤ -1 / 50 := by
      linarith [Erdos692Proof.log_seven_fifths_ge]
    calc (7 / 5 : ℝ) ^ (-(K : ℤ)) * Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40))
        ≤ ((7 / 5 : ℝ) * L ^ (-(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ))) *
            (Real.exp (82 / 5) * L ^ (2 / 5 : ℝ)) :=
          mul_le_mul h75_pow hexp_m0 (by positivity) (by positivity)
      _ = (7 / 5 : ℝ) * Real.exp (82 / 5) * (L ^ (-(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ)) * L ^ (2 / 5 : ℝ)) := by ring
      _ = (7 / 5 : ℝ) * Real.exp (82 / 5) * L ^ (-(7 / 5 : ℝ) * Real.log (7 / 5 : ℝ) + 2 / 5) := by
          rw [← Real.rpow_add hL_pos]
      _ ≤ (7 / 5 : ℝ) * Real.exp (82 / 5) * L ^ (-1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp_comb) (by positivity)
  -- Bound alpha2 (H2 coefficient) ≤ 2 * (2 + 8 * exp 36) * exp 12 * L^(-1/50)
  have halpha2 : (10 / 7 : ℝ) ^ K * Real.exp (-(3 / 10 : ℝ) * (Real.log L - 40)) *
        (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * L ^ (-3 / 10 : ℝ)) ≤
      2 * (2 + 8 * Real.exp 36) * Real.exp 12 * L ^ (-1 / 50 : ℝ) := by
    have hK_le : (K : ℝ) ≤ (7 / 5 : ℝ) * Real.log L :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL_ge1))
    have h107_pow : (10 / 7 : ℝ) ^ K ≤ L ^ ((7 / 5 : ℝ) * (37 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast (10 / 7 : ℝ) K]
      calc (10 / 7 : ℝ) ^ (K : ℝ)
          ≤ (10 / 7 : ℝ) ^ ((7 / 5 : ℝ) * Real.log L) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
        _ = L ^ ((7 / 5 : ℝ) * Real.log (10 / 7 : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10 / 7), Real.rpow_def_of_pos hL_pos]
            congr 1; ring
        _ ≤ L ^ ((7 / 5 : ℝ) * (37 / 100 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith [Erdos692Proof.log_ten_sevenths_le])
    have hexp_L : Real.exp (-(3 / 10 : ℝ) * (Real.log L - 40)) = Real.exp 12 * L ^ (-3 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
      congr 1; ring
    rw [hexp_L]
    calc (10 / 7 : ℝ) ^ K * (Real.exp 12 * L ^ (-3 / 10 : ℝ)) *
            (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * L ^ (-3 / 10 : ℝ))
        ≤ L ^ ((7 / 5 : ℝ) * (37 / 100 : ℝ)) * (Real.exp 12 * L ^ (-3 / 10 : ℝ)) *
            (2 * (2 + 8 * Real.exp 36) * L ^ (3 / 100 : ℝ) * L ^ (-3 / 10 : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right h107_pow (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT_le (by positivity)) (by positivity)
          · positivity
          · positivity
      _ = 2 * (2 + 8 * Real.exp 36) * Real.exp 12 *
            (((L ^ ((7 / 5 : ℝ) * (37 / 100 : ℝ)) * L ^ (-3 / 10 : ℝ)) * L ^ (3 / 100 : ℝ)) * L ^ (-3 / 10 : ℝ)) := by
          ring
      _ = 2 * (2 + 8 * Real.exp 36) * Real.exp 12 *
            L ^ ((7 / 5 : ℝ) * (37 / 100 : ℝ) + (-3 / 10 : ℝ) + (3 / 100 : ℝ) + (-3 / 10 : ℝ)) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      _ ≤ 2 * (2 + 8 * Real.exp 36) * Real.exp 12 * L ^ (-1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
  -- Bound alpha3 (E2 coefficient) ≤ 432 * L^(-1/50)
  have halpha3 : 108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) ≤ 432 * L ^ (-1 / 50 : ℝ) := by
    have hT1_ge1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ T + 1 by omega)
    have h1 := Erdos692Proof.log_add_one_div_le_rpow hT1_ge1
    have h2 : (((T + 1 : ℕ) : ℝ)) ^ (-2 / 3 : ℝ) ≤ L ^ (-1 / 50 : ℝ) := by
      have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      calc ((T : ℝ) + 1) ^ (-2 / 3 : ℝ)
          ≤ (L ^ (3 / 100 : ℝ)) ^ (-2 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL_pos _) (le_of_lt hT1_gt) (by norm_num)
        _ = L ^ ((3 / 100 : ℝ) * (-2 / 3 : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hL_pos)]
        _ = L ^ (-1 / 50 : ℝ) := by norm_num
    have h3 : 108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ) =
        108 * ((Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) := by ring
    rw [h3]
    calc 108 * ((Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ))
        ≤ 108 * (4 * ((T + 1 : ℕ) : ℝ) ^ (-2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 432 * ((T + 1 : ℕ) : ℝ) ^ (-2 / 3 : ℝ) := by ring
      _ ≤ 432 * L ^ (-1 / 50 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  -- Apply density_le_of_eventually_card_le
  set R_const : ℝ :=
    (7 / 5 : ℝ) ^ (-(K : ℤ)) * (7 / 5 : ℝ) ^ ((Finset.Icc 1 m0).filter Nat.Prime).card +
    (10 / 7 : ℝ) ^ K * (m0 : ℝ) * (13 / 10 : ℝ) ^ ((Finset.Icc 1 m0).filter Nat.Prime).card +
    (m : ℝ) * (2 : ℝ) ^ m
  have hmain_eq : ((7 / 5 : ℝ) * Real.exp (82 / 5) + 2 * (2 + 8 * Real.exp 36) * Real.exp 12 + 432) /
        L ^ (1 / 50 : ℝ) =
      ((7 / 5 : ℝ) * Real.exp (82 / 5) + 2 * (2 + 8 * Real.exp 36) * Real.exp 12 + 432) *
        L ^ (-1 / 50 : ℝ) := by
    rw [show (-1 / 50 : ℝ) = -(1 / 50 : ℝ) by ring, Real.rpow_neg (le_of_lt hL_pos), div_eq_mul_inv]
  rw [hmain_eq]
  apply Erdos692Proof.density_le_of_eventually_card_le (hδ n m) (R := R_const)
  intro b _
  classical
  set P0 := (Finset.Icc 1 m0).filter Nat.Prime
  set H1 := (Finset.Ico 1 b).filter (fun x => K ≤ (P0.filter (· ∣ x)).card)
  set H2 := (Finset.Ico 1 b).filter (fun x =>
      (∃ d ∈ Finset.Ioc n m0, d ∣ x) ∧ (P0.filter (· ∣ x)).card < K)
  set E2 := (Finset.Ico 1 b).filter (fun x =>
      x ∈ exactlyOneDivisorIn n m ∧ ∃ d ∈ Finset.Ioo m0 m, d ∣ x)
  have hncard_le : ((exactlyOneDivisorIn n m ∩ Set.Ico 1 b).ncard : ℝ) ≤
      (H1.card : ℝ) + (H2.card : ℝ) + (E2.card : ℝ) := by
    have hsub : exactlyOneDivisorIn n m ∩ Set.Ico 1 b ⊆ ((H1 ∪ H2 ∪ E2 : Finset ℕ) : Set ℕ) := by
      intro x hx
      rcases hx with ⟨hx1, hxIco⟩
      have hx_mem_Ico : x ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr hxIco
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      by_cases hK : K ≤ (P0.filter (· ∣ x)).card
      · left; left; exact Finset.mem_filter.mpr ⟨hx_mem_Ico, hK⟩
      · push Not at hK
        have hne : {d ∈ Set.Ioo n m | d ∣ x}.Nonempty := by
          apply Set.nonempty_of_ncard_ne_zero
          rw [hx1]; norm_num
        rcases hne with ⟨d, ⟨hd_gt, hd_lt⟩, hdx⟩
        by_cases hdm0 : d ≤ m0
        · left; right
          exact Finset.mem_filter.mpr ⟨hx_mem_Ico, ⟨d, Finset.mem_Ioc.mpr ⟨hd_gt, hdm0⟩, hdx⟩, hK⟩
        · right
          push Not at hdm0
          exact Finset.mem_filter.mpr ⟨hx_mem_Ico, hx1, ⟨d, Finset.mem_Ioo.mpr ⟨hdm0, hd_lt⟩, hdx⟩⟩
    have hnat : (exactlyOneDivisorIn n m ∩ Set.Ico 1 b).ncard ≤ H1.card + H2.card + E2.card := by
      calc (exactlyOneDivisorIn n m ∩ Set.Ico 1 b).ncard
          ≤ (((H1 ∪ H2 ∪ E2 : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (H1 ∪ H2 ∪ E2).card := Set.ncard_coe_finset _
        _ ≤ (H1 ∪ H2).card + E2.card := Finset.card_union_le _ _
        _ ≤ H1.card + H2.card + E2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    exact_mod_cast hnat
  have hH1 : (H1.card : ℝ) ≤
      ((7 / 5 : ℝ) ^ (-(K : ℤ)) * Real.exp ((2 / 5 : ℝ) * (Real.log (Real.log (m0 : ℝ)) + 40))) * (b : ℝ) +
        (7 / 5 : ℝ) ^ (-(K : ℤ)) * (7 / 5 : ℝ) ^ P0.card := by
    convert Erdos692Proof.card_H1_le m0 K b hm0_ge3 using 2
  have hH2 : (H2.card : ℝ) ≤
      ((10 / 7 : ℝ) ^ K * Real.exp (-(3 / 10 : ℝ) * (Real.log L - 40)) *
        (2 * (2 + 8 * Real.exp 36) * (T : ℝ) * L ^ (-3 / 10 : ℝ))) * (b : ℝ) +
        (10 / 7 : ℝ) ^ K * (m0 : ℝ) * (13 / 10 : ℝ) ^ P0.card := by
    convert Erdos692Proof.card_H2_le n T K b hn3 using 2
    congr 1; ext x; simp [H2, m0, P0]
  have hE2 : (E2.card : ℝ) ≤
      (108 * (Real.log ((T + 1 : ℕ) : ℝ) + 1) / ((T + 1 : ℕ) : ℝ)) * (b : ℝ) + (m : ℝ) * (2 : ℝ) ^ m := by
    by_cases hm_gt : m0 + 1 < m
    · convert Erdos692Proof.card_E2_le n m T b hn3 hT_ge10 hm_gt using 2
      congr 1; ext x; simp [E2, m0]
    · have hE2_empty : E2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases (Finset.mem_filter.mp hx).2.2 with ⟨d, hd, _⟩
        simp only [Finset.mem_Ioo] at hd
        omega
      rw [hE2_empty, Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ Real.log ((T + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ T + 1 by omega))
      positivity
  have h1 := mul_le_mul_of_nonneg_right halpha1 (Nat.cast_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right halpha2 (Nat.cast_nonneg b)
  have h3 := mul_le_mul_of_nonneg_right halpha3 (Nat.cast_nonneg b)
  have hR : R_const =
      (7 / 5 : ℝ) ^ (-(K : ℤ)) * (7 / 5 : ℝ) ^ P0.card +
      (10 / 7 : ℝ) ^ K * (m0 : ℝ) * (13 / 10 : ℝ) ^ P0.card +
      (m : ℝ) * (2 : ℝ) ^ m := rfl
  linarith

end Erdos692
