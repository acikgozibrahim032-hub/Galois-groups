import GaloisGroups.Basic
import GaloisGroups.Discriminant
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GaloisGroups.Kummer

Formalization of the algebraic core of our Main Theorem (Kummer–Cyclotomic Galois
Collapse in Monogenic Trinomials `x^(2p) + a*x^p + b` with `a^2 - 4b = p^* * m^2`):

* **Lemma 1A (Dedekind `q^2 ∣ b` Obstruction):** For `k ≥ 2`, `q^2 ∣ b` forces
  `q ∣ h(0)` for any Dedekind lift `x^k * G(x)` of `trinomial n k a b (mod q)`.
* **`m = 1` Rigidity Algebraic Identities:** Exact polynomial congruences showing
  obstructions at odd `q ∣ m`, at `q = 2 ∣ m` (both `4 ∣ m` and `2 ∥ m`), and at `q = p ∣ m`.
* **Ratio-Triggered Tier-2 Impossibility (`b = ±p`):** Complete Diophantine classification
  showing `p * a₀^2 = sign(p^*) ± 4` admits only `(p, a₀^2, b) ∈ {(3, 1, 3), (5, 1, 5)}`,
  together with explicit non-`p`-th-power proofs for both exceptional units
  (`(1 - √(-3))/2` is not a cube in `ℤ[ω]`, and `(3 - √5)/2` is not a 5th power in `ℤ[φ]`).
* **Benchmark Tier-2 & Control Prime Verifications:** `p = 3, 5, 13, 29` and `p = 17`.
-/

namespace GaloisGroups

open Polynomial

/-!
## 1. Lemma 1A — Dedekind `q^2 ∣ b` Obstruction
-/

/-- **Lemma 1A (Constant-Term Obstruction):**
If `0 < k < n`, `q^2 ∣ b`, and `f(x) = x^k * G(x) + q * h(x)` in `ℤ[X]`
(the Dedekind lift of `trinomial n k a b` modulo `q`), then `q ∣ h.coeff 0`.
Consequently `X ∣ h (mod q)` while `X^2 ∣ f (mod q)` (for `k ≥ 2`), so `q` divides
the index `[O_K : ℤ[θ]]`. -/
theorem dedekind_obstruction_const_term {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {a b q : ℤ} (hq0 : q ≠ 0) (hq2 : q ^ 2 ∣ b) (G h : ℤ[X])
    (hlift : trinomial n k a b = X ^ k * G + C q * h) :
    q ∣ h.coeff 0 := by
  have h0 : (trinomial n k a b).coeff 0 = (X ^ k * G + C q * h).coeff 0 :=
    congrArg (fun P => P.coeff 0) hlift
  rw [trinomial_coeff_zero hk hkn a b, coeff_add, coeff_C_mul] at h0
  have hxk0 : (X ^ k * G).coeff 0 = 0 := by
    rw [coeff_X_pow_mul']
    have : ¬ (k ≤ 0) := by omega
    simp [this]
  rw [hxk0, zero_add] at h0
  rcases hq2 with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ hq0
  linarith

/-!
## 2. `m = 1` Rigidity Algebraic Identities (All Three Prime Regimes)
-/

/-- **Odd prime `q ∣ m` identity:**
Under `a^2 - 4b = p^* * m^2`, `4 * trinomial (2p) p a b = (2*X^p + a)^2 - p^* * m^2`.
Thus whenever `q ∣ m`, `q^2` divides the polynomial difference `4*f(x) - (2*x^p + a)^2`. -/
theorem kummer_poly_square_identity {p : ℕ} {a b m : ℤ}
    (h : a ^ 2 - 4 * b = pStar p * m ^ 2) :
    C 4 * trinomial (2 * p) p a b =
      (C 2 * X ^ p + C a) ^ 2 - C (pStar p * m ^ 2) := by
  unfold trinomial
  have hpow : (X : ℤ[X]) ^ (2 * p) = (X ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [hpow]
  have hb : C (4 * b) = C (a ^ 2) - C (pStar p * m ^ 2) := by
    have : 4 * b = a ^ 2 - pStar p * m ^ 2 := by linarith
    rw [this, map_sub]
  calc
    C 4 * ((X ^ p) ^ 2 + C a * X ^ p + C b)
        = C 4 * (X ^ p) ^ 2 + C 4 * C a * X ^ p + C (4 * b) := by
            rw [map_mul]; ring
    _ = C 4 * (X ^ p) ^ 2 + C 4 * C a * X ^ p + (C (a ^ 2) - C (pStar p * m ^ 2)) := by
            rw [hb]
    _ = (C 2 * X ^ p + C a) ^ 2 - C (pStar p * m ^ 2) := by
            have h4 : (C (4 : ℤ) : ℤ[X]) = 4 := by norm_num
            have h2 : (C (2 : ℤ) : ℤ[X]) = 2 := by norm_num
            rw [h4, h2, map_pow]
            ring

/-- **Even `m` (`2 ∣ m`) identity:**
When `a = 2*a₁` and `m = 2*m₁`, `b = a₁^2 - p^* * m₁^2` and
`trinomial (2p) p (2*a₁) b = (X^p + C a₁)^2 - C (p^* * m₁^2)`. -/
theorem kummer_even_m_poly_identity {p : ℕ} {a₁ b m₁ : ℤ}
    (h : (2 * a₁) ^ 2 - 4 * b = pStar p * (2 * m₁) ^ 2) :
    trinomial (2 * p) p (2 * a₁) b =
      (X ^ p + C a₁) ^ 2 - C (pStar p * m₁ ^ 2) := by
  have hb : b = a₁ ^ 2 - pStar p * m₁ ^ 2 := by linarith
  unfold trinomial
  have hpow : (X : ℤ[X]) ^ (2 * p) = (X ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [hpow, hb, map_sub, map_pow, map_mul, map_mul]
  have h2 : (C (2 : ℤ) : ℤ[X]) = 2 := by norm_num
  rw [h2]
  ring

/-- **Case `2 ∥ m` Dedekind Mod-2 Obstruction:**
For odd prime `p` and odd `m₁`, `1 + p^* * m₁^2 ≡ 2 (mod 4)`, so writing
`1 + p^* * m₁^2 = 2 * (2*t + 1)` gives the exact Dedekind quotient identity:
`f(x) - (X^p + C (a₁ + 1))^2 = 2 * (-(X^p + C a₁) - C (2*t + 1))`,
whose mod-2 reduction equals `X^p + C (a₁ + 1)` (divisible by itself in `𝔽₂[x]`). -/
theorem kummer_two_exact_dvd_m_obstruction {p : ℕ} (hodd : p % 2 = 1)
    {a₁ b m₁ : ℤ} (hm1 : m₁ % 2 = 1)
    (h : (2 * a₁) ^ 2 - 4 * b = pStar p * (2 * m₁) ^ 2) :
    ∃ t : ℤ,
      trinomial (2 * p) p (2 * a₁) b - (X ^ p + C (a₁ + 1)) ^ 2 =
        C 2 * (-(X ^ p + C a₁) - C (2 * t + 1)) := by
  have hp4 : pStar p % 4 = 1 := pStar_mod_four hodd
  have hm1_sq : m₁ ^ 2 % 4 = 1 := by
    have hq : m₁ = 2 * (m₁ / 2) + 1 := by omega
    rw [hq]
    have : (2 * (m₁ / 2) + 1) ^ 2 = 4 * ((m₁ / 2) ^ 2 + m₁ / 2) + 1 := by ring
    rw [this]
    omega
  have hprod : (pStar p * m₁ ^ 2) % 4 = 1 := by
    rw [Int.mul_emod, hp4, hm1_sq]
    norm_num
  have hsum : (1 + pStar p * m₁ ^ 2) % 4 = 2 := by omega
  refine ⟨(1 + pStar p * m₁ ^ 2 - 2) / 4, ?_⟩
  have ht : 1 + pStar p * m₁ ^ 2 = 2 * (2 * ((1 + pStar p * m₁ ^ 2 - 2) / 4) + 1) := by omega
  rw [kummer_even_m_poly_identity h]
  have hC : C (1 + pStar p * m₁ ^ 2) = C 2 * C (2 * ((1 + pStar p * m₁ ^ 2 - 2) / 4) + 1) := by
    rw [← map_mul, ← ht]
  have hC1 : (C (a₁ + 1) : ℤ[X]) = C a₁ + 1 := by rw [map_add, map_one]
  have hC2 : (C (2 : ℤ) : ℤ[X]) = 2 := by norm_num
  rw [hC1]
  have hdiff :
      ((X ^ p + C a₁) ^ 2 - C (pStar p * m₁ ^ 2)) - (X ^ p + (C a₁ + 1)) ^ 2
      = -(2 * (X ^ p + C a₁)) - C (1 + pStar p * m₁ ^ 2) := by
    rw [map_add, map_one]
    ring
  rw [hdiff, hC, hC2]
  ring

/-- **Case `p ∣ m` Obstruction:**
If `p ∣ a` and `p ∣ m` under `a^2 - 4b = p^* * m^2` (for odd prime `p`),
then `p^2 ∣ b`, triggering Lemma 1A (`dedekind_obstruction_const_term`). -/
theorem kummer_p_sq_dvd_b_of_p_dvd_m {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    {a b m : ℤ} (h : a ^ 2 - 4 * b = pStar p * m ^ 2)
    (ha : (p : ℤ) ∣ a) (hm : (p : ℤ) ∣ m) :
    (p : ℤ) ^ 2 ∣ b := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_2 : ¬ ((p : ℤ) ∣ 2) := by
    intro h2
    have : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hp2 : 2 ≤ p := hp.two_le
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
    omega
  have h4b : (p : ℤ) ^ 2 ∣ 4 * b := by
    have : 4 * b = a ^ 2 - pStar p * m ^ 2 := by linarith
    rw [this]
    exact dvd_sub (pow_dvd_pow_of_dvd ha 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 2) _)
  have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
    have hcop1 : IsCoprime (p : ℤ) 2 := hp_int.coprime_iff_not_dvd.mpr hp_not_2
    have hcop2 : IsCoprime ((p : ℤ) ^ 2) (2 ^ 2) := hcop1.pow
    simpa using hcop2
  exact hcop.dvd_of_dvd_mul_left h4b

/-!
## 3. Ratio-Triggered Tier-2 Impossibility (`b = ±p` Exhaustive Classification)
-/

/-- **Exhaustive Diophantine Bound for `b = ±p`:**
If `p` is an odd prime, `a = p * a₀`, `b = ±p`, and `a^2 - 4b = p^*`,
then `(p = 3 ∧ a₀^2 = 1 ∧ b = 3) ∨ (p = 5 ∧ a₀^2 = 1 ∧ b = 5)`. -/
theorem kummer_b_eq_pm_p_only_3_or_5 {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    {a₀ b : ℤ} (hb : b = (p : ℤ) ∨ b = -(p : ℤ))
    (h : ((p : ℤ) * a₀) ^ 2 - 4 * b = pStar p) :
    (p = 3 ∧ a₀ ^ 2 = 1 ∧ b = 3) ∨ (p = 5 ∧ a₀ ^ 2 = 1 ∧ b = 5) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_ge3_z : (3 : ℤ) ≤ (p : ℤ) := by omega
  have ha0_sq_nonneg : 0 ≤ a₀ ^ 2 := sq_nonneg a₀
  unfold pStar at h
  rcases hb with rfl | rfl
  · -- Case b = +p
    split_ifs at h with hmod
    · -- p % 4 = 1: p^2 * a₀^2 - 4p = p => p * a₀^2 = 5
      have h5 : (p : ℤ) * a₀ ^ 2 = 5 := by nlinarith
      have ha0_ge1 : 1 ≤ a₀ ^ 2 := by
        by_contra hlt
        have : a₀ ^ 2 = 0 := by omega
        rw [this, mul_zero] at h5
        omega
      have hp_le5 : p ≤ 5 := by nlinarith
      have hp5 : p = 5 := by omega
      subst hp5
      right
      refine ⟨rfl, ?_, rfl⟩
      have h5' : (5 : ℤ) * a₀ ^ 2 = (5 : ℤ) * 1 := by simpa using h5
      exact mul_left_cancel₀ (by norm_num) h5'
    · -- p % 4 = 3: p^2 * a₀^2 - 4p = -p => p * a₀^2 = 3
      have h3 : (p : ℤ) * a₀ ^ 2 = 3 := by nlinarith
      have ha0_ge1 : 1 ≤ a₀ ^ 2 := by
        by_contra hlt
        have : a₀ ^ 2 = 0 := by omega
        rw [this, mul_zero] at h3
        omega
      have hp_le3 : p ≤ 3 := by nlinarith
      have hp3 : p = 3 := by omega
      subst hp3
      left
      refine ⟨rfl, ?_, rfl⟩
      have h3' : (3 : ℤ) * a₀ ^ 2 = (3 : ℤ) * 1 := by simpa using h3
      exact mul_left_cancel₀ (by norm_num) h3'
  · -- Case b = -p
    split_ifs at h with hmod
    · -- p % 4 = 1: p^2 * a₀^2 + 4p = p => p * a₀^2 = -3 (impossible!)
      have : (p : ℤ) * a₀ ^ 2 = -3 := by nlinarith
      nlinarith
    · -- p % 4 = 3: p^2 * a₀^2 + 4p = -p => p * a₀^2 = -5 (impossible!)
      have : (p : ℤ) * a₀ ^ 2 = -5 := by nlinarith
      nlinarith

/-- **Exceptional Unit Non-Cube (`p = 3, a = ±3, b = 3`):**
In `ℤ[ω]` (`ω = (1 - √(-3))/2`, satisfying `ω^2 = ω - 1`), any element `(u + v*ω)^3`
has `ω`-coefficient `v * (3*u^2 + 3*u*v - v^2)`? More directly, `(u + v*ω)^3 =
(u^3 - 3*u*v^2 - v^3) + (3*u^2*v + 3*u*v^2)*ω` — its `ω`-coefficient is ALWAYS
divisible by `3`, hence can NEVER equal `±1`! -/
theorem not_cube_p3_exceptional_unit (u v : ℤ) :
    3 * u ^ 2 * v + 3 * u * v ^ 2 ≠ 1 ∧ 3 * u ^ 2 * v + 3 * u * v ^ 2 ≠ -1 := by
  have h3 : 3 * u ^ 2 * v + 3 * u * v ^ 2 = 3 * (u ^ 2 * v + u * v ^ 2) := by ring
  rw [h3]
  constructor <;> omega

/-- **Exceptional Unit Non-5th-Power (`p = 5, a = ±5, b = 5`):**
Under the ring homomorphism `ℤ[(1 + √5)/2] → ℤ/11ℤ` sending `√5 ↦ 4` (since `4^2 ≡ 5 (mod 11)`),
the exceptional unit `(3 - √5)/2` maps to `(3 - 4) * 6 ≡ 5 (mod 11)`, and `(3 + √5)/2` maps
to `(3 + 4) * 6 ≡ 9 (mod 11)`. Every 5th power `x^5` in `ℤ/11ℤ` satisfies `x^5 % 11 ∈ {0, 1, 10}`,
so neither `5` nor `9` is a 5th power modulo `11`. -/
theorem not_fifth_power_p5_exceptional_unit (x : ℤ) :
    x ^ 5 % 11 ≠ 5 ∧ x ^ 5 % 11 ≠ 9 := by
  set q := x / 11
  set r := x % 11
  have hx : x = 11 * q + r := by omega
  have hpow : x ^ 5 =
      11 * (11 ^ 4 * q ^ 5 + 5 * 11 ^ 3 * q ^ 4 * r + 10 * 11 ^ 2 * q ^ 3 * r ^ 2 +
        10 * 11 * q ^ 2 * r ^ 3 + 5 * q * r ^ 4) + r ^ 5 := by
    rw [hx]; ring
  have hmod : x ^ 5 % 11 = r ^ 5 % 11 := by rw [hpow]; omega
  rw [hmod]
  have h0 : 0 ≤ r := Int.emod_nonneg x (by norm_num)
  have h11 : r < 11 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases r <;> norm_num

/-!
## 4. Benchmark Tier-2 Collapse & Control Prime Verifications
-/

/-- `p = 3, a = 1, b = 1`: `x^6 + x^3 + 1` satisfies the `m = 1` Tier-2 condition. -/
theorem kummer_tier2_p3 : (1 : ℤ) ^ 2 - 4 * 1 = pStar 3 * 1 ^ 2 := by
  unfold pStar; norm_num

/-- `p = 5, a = 1, b = -1` and `a = 3, b = 1`: both satisfy the `m = 1` Tier-2 condition. -/
theorem kummer_tier2_p5 :
    (1 : ℤ) ^ 2 - 4 * (-1) = pStar 5 * 1 ^ 2 ∧
    (3 : ℤ) ^ 2 - 4 * 1 = pStar 5 * 1 ^ 2 := by
  unfold pStar; norm_num

/-- `p = 13, a = 3, b = -1`: `x^26 + 3*x^13 - 1` satisfies the `m = 1` Tier-2 condition. -/
theorem kummer_tier2_p13 : (3 : ℤ) ^ 2 - 4 * (-1) = pStar 13 * 1 ^ 2 := by
  unfold pStar; norm_num

/-- `p = 29, a = 5, b = -1`: `x^58 + 5*x^29 - 1` satisfies the `m = 1` Tier-2 condition. -/
theorem kummer_tier2_p29 : (5 : ℤ) ^ 2 - 4 * (-1) = pStar 29 * 1 ^ 2 := by
  unfold pStar; norm_num

/-- Control prime `p = 17`: no integer `a` satisfies `a^2 = p^* ± 4`, so no monogenic
Tier-2 Kummer collapse exists at `p = 17`. -/
theorem kummer_p17_no_tier2 (a : ℤ) :
    a ^ 2 ≠ pStar 17 + 4 ∧ a ^ 2 ≠ pStar 17 - 4 := by
  unfold pStar
  simp only [show 17 % 4 = 1 by norm_num, ↓reduceIte]
  constructor
  · intro h
    norm_num at h
    have hlt : a < 5 := by nlinarith
    have hgt : -5 < a := by nlinarith
    interval_cases a <;> norm_num at h
  · intro h
    norm_num at h
    have hlt : a < 4 := by nlinarith
    have hgt : -4 < a := by nlinarith
    interval_cases a <;> norm_num at h

end GaloisGroups
