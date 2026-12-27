# Erdős Problem 692 — Uniform Upper Bound on $\delta_1(n, m)$ (Lean 4)

Formalized in Lean 4 by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`).

## Target Statement

Adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/692.lean) (`FormalConjectures/ErdosProblems/692.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):

```lean
namespace Erdos692

def exactlyOneDivisorIn (n m : ℕ) : Set ℕ :=
  {x | {d ∈ Set.Ioo n m | d ∣ x}.ncard = 1}

def IsDelta₁ (n m : ℕ) (δ : ℝ) : Prop :=
  (exactlyOneDivisorIn n m).HasDensity δ

theorem erdos_692.variants.erdos_upper_bound :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ m, δ n m ≤ C / Real.log n ^ c
```

## Proof Overview

A completely self-contained, elementary proof establishing `erdos_692.variants.erdos_upper_bound` with explicit exponent $c = 1/50$:

1. **Elementary Chebyshev and Mertens estimates (Section 1)**:
   - Proves $\theta(n) \le (\log 4)\, n$ via central binomial coefficients $\binom{2k}{k} \le 4^k$, $\psi(n) \le 4n$, Mertens' first estimate $\left|\sum_{p \le n} \frac{\log p}{p} - \log n\right| \le 12$ via Legendre's formula and Stirling bounds on $\log(n!)$, and Mertens' second estimate $\left|\sum_{p \le n} \frac{1}{p} - \log\log n\right| \le 40$ via summation by parts.
2. **Inclusion–exclusion product weights and density bridge (Section 2)**:
   - Proves `sum_prod_one_add_dvd_approx`: for any finite set of primes $P$ and $t \in \mathbb{R}$, $\sum_{y=1}^{Y} \prod_{p \in P}(1 + t \cdot \mathbf{1}_{p \mid y}) = Y \prod_{p \in P}(1 + t/p) + O((1 + |t|)^{|P|})$, together with `density_le_of_eventually_card_le`.
3. **Halberstam–Richert multiplicative weight bound (Section 3)**:
   - For $f(d) = \prod_{p \mid d} \frac{7/10}{1 - 3/(10 p)}$, proves $\sum_{1 \le d \le X} f(d) \le (2 + 8 e^{36}) X (\log X)^{-3/10}$ via $\log d = \sum_{p^k \mid d} \log p$, Chebyshev's $\psi(X) \le 4X$, and an Euler-product bound on $\sum_{1 \le m \le X} f(m)/m$.
4. **Selberg upper-bound sieve on shifted intervals (Section 4)**:
   - Proves `selberg_sieve_interval`: for any $A, L \ge 0$ and $z \ge 2$, the number of integers in $(A, A + L]$ free of prime factors $\le z$ is at most $L / \log z + z^2$, using the squarefree Selberg weights $\lambda_d$ and the lower bound $\log z \le G(z) = \sum_{r \le z,\ \mu^2(r)=1} 1/\varphi(r)$.
5. **Three-regime density decomposition (Sections 5–6)**:
   - For large $n$ ($\log n \ge 10^{34}$), set $T = \lfloor (\log n)^{3/100} \rfloor$, $m_0 = n \cdot 2^T$, and $K = \lfloor \frac{7}{5} \log\log n \rfloor$.
   - **Regime $H_1$** ($\omega_{\le m_0}(x) \ge K$): bounded via the $(7/5)^{\omega_{\le m_0}(x)}$ Rankin trick, yielding $\ll (\log n)^{-1/15}$.
   - **Regime $H_2$** (unique divisor $d \in (n, m_0]$ and $\omega_{\le m_0}(x) < K$): bounded via the $(7/10)^{\omega_{\le m_0}(x)}$ Rankin trick, dyadic splitting over $(2^r n, 2^{r+1} n]$, and the Halberstam–Richert bound, yielding $\ll (\log n)^{-52/1000}$.
   - **Regime $E_2$** (unique divisor $d \in (m_0, m)$): uniqueness forces every prime $p \mid d$ to satisfy $n p \ge d$ and every prime $q \mid (x/d)$ to satisfy $d q \ge m$; combining the Selberg sieve on each dyadic block $(2^j n, 2^{j+1} n]$ with $\prod_{q \le z}(1 - 1/q) \le 1/\log z$ and the harmonic convolution $\sum_{j=T}^{J} \frac{1}{j(J - j + 1)} \ll \frac{\log(T+1)+1}{T+1}$ yields $\ll (\log n)^{-1/50}$.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build: `lake build Challenge Solution`
- Axioms used: `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 warnings, 0 `native_decide`).

## References

- P. Erdős, *Some unconventional problems in number theory*, Astérisque **61** (1979), 73–82 (`[Er79e]`).
- K. Ford, *The distribution of integers with a divisor in a given interval*, Ann. of Math. (2) **168** (2008), 367–433 (`[Fo08]`).
- Erdős Problems, Problem #692: <https://www.erdosproblems.com/692>.
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/692.lean`.
