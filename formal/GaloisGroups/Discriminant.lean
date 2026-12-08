import GaloisGroups.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GaloisGroups.Discriminant

Swan's (1962) exact trinomial discriminant formula for `x^n + a*x^k + b`,
the even-gcd alternating criterion (Lemma 1B Part 1), and the exact Kummer
specialization for `x^(2p) + a*x^p + b` with `a^2 - 4b = p^* * m^2`.

## References
* R. G. Swan (1962), *Factorization of polynomials over finite fields*,
  Pacific J. Math. 12(3), 1099–1106 (Theorem 2).
-/

namespace GaloisGroups

/-- The inner Swan factor for `x^n + a*x^k + b`, where `d = gcd(n, k)`, `n₁ = n/d`, `k₁ = k/d`:
`n^n₁ * b^(n₁ - k₁) - (-1)^n₁ * (n - k)^(n₁ - k₁) * k^k₁ * a^n₁`. -/
def swanInner (n k : ℕ) (a b : ℤ) : ℤ :=
  let d := Nat.gcd n k
  let n1 := n / d
  let k1 := k / d
  (n : ℤ) ^ n1 * b ^ (n1 - k1) -
    (-1 : ℤ) ^ n1 * ((n - k : ℕ) : ℤ) ^ (n1 - k1) * (k : ℤ) ^ k1 * a ^ n1

/-- Swan's (1962, Theorem 2) exact discriminant of `x^n + a*x^k + b` (`0 < k < n`). -/
def swanDiscriminant (n k : ℕ) (a b : ℤ) : ℤ :=
  (-1 : ℤ) ^ (n * (n - 1) / 2) * b ^ (k - 1) * (swanInner n k a b) ^ (Nat.gcd n k)

/-- For `n = 2, k = 1`, Swan's formula recovers the quadratic discriminant `a^2 - 4b`. -/
theorem swanDiscriminant_quadratic (a b : ℤ) :
    swanDiscriminant 2 1 a b = a ^ 2 - 4 * b := by
  unfold swanDiscriminant swanInner
  norm_num
  ring

/-- For `n = 3, k = 1`, Swan's formula recovers the depressed cubic discriminant `-4a^3 - 27b^2`. -/
theorem swanDiscriminant_depressed_cubic (a b : ℤ) :
    swanDiscriminant 3 1 a b = -4 * a ^ 3 - 27 * b ^ 2 := by
  unfold swanDiscriminant swanInner
  norm_num
  ring

/-- For `n = 3, k = 2`, Swan's formula recovers `-4a^3*b - 27b^2`. -/
theorem swanDiscriminant_cubic_k2 (a b : ℤ) :
    swanDiscriminant 3 2 a b = -4 * a ^ 3 * b - 27 * b ^ 2 := by
  unfold swanDiscriminant swanInner
  norm_num
  ring

private lemma neg_one_pow_tri_of_even {n : ℕ} (hn : 2 ∣ n) :
    (-1 : ℤ) ^ (n * (n - 1) / 2) = (-1 : ℤ) ^ (n / 2) := by
  rcases hn with ⟨m, rfl⟩
  have h1 : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    have : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have h2 : 2 * m / 2 = m := Nat.mul_div_right m (by norm_num)
  rw [h1, h2]
  cases m with
  | zero => simp
  | succ m' =>
    have hodd : Odd (2 * (m' + 1) - 1) := by
      refine ⟨m', ?_⟩
      omega
    rw [pow_mul]
    have hneg : ((-1 : ℤ) ^ (m' + 1)) ^ (2 * (m' + 1) - 1) = (-1 : ℤ) ^ (m' + 1) := by
      rcases Nat.even_or_odd (m' + 1) with he | ho
      · rw [Even.neg_one_pow he, one_pow]
      · rw [Odd.neg_one_pow ho, Odd.neg_one_pow hodd]
    exact hneg

/-- Factoring out the square part of `swanDiscriminant` when `gcd(n, k)` is even. -/
theorem swanDiscriminant_even_gcd_eq {n k : ℕ} (hk : 0 < k) (heven : 2 ∣ Nat.gcd n k)
    (a b : ℤ) :
    swanDiscriminant n k a b =
      ((-1 : ℤ) ^ (n / 2) * b) * (b ^ ((k - 2) / 2) * (swanInner n k a b) ^ (Nat.gcd n k / 2)) ^ 2 := by
  have hd_n : 2 ∣ n := dvd_trans heven (Nat.gcd_dvd_left n k)
  have hd_k : 2 ∣ k := dvd_trans heven (Nat.gcd_dvd_right n k)
  unfold swanDiscriminant
  rw [neg_one_pow_tri_of_even hd_n]
  rcases heven with ⟨d', hd'⟩
  rcases hd_k with ⟨k', hk'⟩
  have hk'_pos : 1 ≤ k' := by omega
  have hk_sub : k - 1 = 1 + 2 * (k' - 1) := by omega
  have hk_div : (k - 2) / 2 = k' - 1 := by omega
  have hd_div : Nat.gcd n k / 2 = d' := by
    rw [hd']
    exact Nat.mul_div_right d' (by norm_num)
  rw [hd_div, hk_div, hd', hk_sub]
  rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul]
  have hmul1 : (k' - 1) * 2 = 2 * (k' - 1) := Nat.mul_comm _ _
  have hmul2 : d' * 2 = 2 * d' := Nat.mul_comm _ _
  rw [hmul1, hmul2]
  ring

/-- **Lemma 1B (Part 1, Integer Form):**
When `0 < k < n`, `2 ∣ gcd(n, k)`, `b ≠ 0`, and `swanInner n k a b ≠ 0`,
`swanDiscriminant n k a b` is a rational square iff `(-1)^(n/2) * b` is a rational square. -/
theorem swanDiscriminant_isSquare_iff_of_even_gcd {n k : ℕ} (hk : 0 < k)
    (heven : 2 ∣ Nat.gcd n k) {a b : ℤ} (hb : b ≠ 0) (hinner : swanInner n k a b ≠ 0) :
    IsSquare (swanDiscriminant n k a b : ℚ) ↔ IsSquare (((-1 : ℤ) ^ (n / 2) * b : ℤ) : ℚ) := by
  rw [swanDiscriminant_even_gcd_eq hk heven a b]
  set s : ℤ := b ^ ((k - 2) / 2) * (swanInner n k a b) ^ (Nat.gcd n k / 2)
  have hs_ne : (s : ℚ) ≠ 0 := by
    have hs_int : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hinner)
    exact_mod_cast hs_int
  push_cast
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / (s : ℚ), ?_⟩
    field_simp [hs_ne]
    linarith
  · rintro ⟨r, hr⟩
    refine ⟨r * (s : ℚ), ?_⟩
    calc
      ((-1 : ℚ) ^ (n / 2) * (b : ℚ)) * (s : ℚ) ^ 2
          = (r * r) * (s : ℚ) ^ 2 := by rw [hr]
      _ = (r * (s : ℚ)) * (r * (s : ℚ)) := by ring

/-- Exact Swan discriminant specialization for the Kummer family `x^(2p) + a*x^p + b`:
for any odd prime `p`, `swanDiscriminant (2*p) p a b = p^(2p) * b^(p-1) * (a^2 - 4b)^p`. -/
theorem swanDiscriminant_kummer_general {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (a b : ℤ) :
    swanDiscriminant (2 * p) p a b =
      (p : ℤ) ^ (2 * p) * b ^ (p - 1) * (a ^ 2 - 4 * b) ^ p := by
  have hp_pos : 0 < p := hp.pos
  have hgcd : Nat.gcd (2 * p) p = p := by
    have : Nat.gcd (p * 2) p = p := Nat.gcd_mul_right_left p 2
    simpa [mul_comm] using this
  have hn1 : 2 * p / Nat.gcd (2 * p) p = 2 := by
    rw [hgcd]
    exact Nat.mul_div_left 2 hp_pos
  have hk1 : p / Nat.gcd (2 * p) p = 1 := by
    rw [hgcd]
    exact Nat.div_self hp_pos
  have htri : 2 * p * (2 * p - 1) / 2 = p * (2 * p - 1) := by
    have : 2 * p * (2 * p - 1) = 2 * (p * (2 * p - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have hodd_tri : Odd (p * (2 * p - 1)) := by
    have hp_odd : Odd p := Nat.odd_iff.mpr hodd
    have h2p1_odd : Odd (2 * p - 1) := by
      refine ⟨p - 1, ?_⟩
      omega
    exact hp_odd.mul h2p1_odd
  have hp_odd : Odd p := Nat.odd_iff.mpr hodd
  unfold swanDiscriminant swanInner
  rw [htri, Odd.neg_one_pow hodd_tri, hgcd, hn1, hk1]
  have hsub : 2 * p - p = p := by omega
  rw [hsub]
  have hinner_eq :
      ((2 * p : ℕ) : ℤ) ^ 2 * b ^ (2 - 1) -
        (-1 : ℤ) ^ 2 * (p : ℤ) ^ (2 - 1) * (p : ℤ) ^ 1 * a ^ 2
      = -((p : ℤ) ^ 2 * (a ^ 2 - 4 * b)) := by
    push_cast
    ring
  rw [hinner_eq]
  rw [Odd.neg_pow hp_odd, mul_pow, ← pow_mul]
  ring

/-- Under `a^2 - 4b = p^* * m^2`, the Kummer trinomial discriminant collapses to
`p^(2p) * b^(p-1) * (p^*)^p * m^(2p)`. -/
theorem swanDiscriminant_kummer_collapse {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    {a b m : ℤ} (h : a ^ 2 - 4 * b = pStar p * m ^ 2) :
    swanDiscriminant (2 * p) p a b =
      (p : ℤ) ^ (2 * p) * b ^ (p - 1) * (pStar p) ^ p * m ^ (2 * p) := by
  rw [swanDiscriminant_kummer_general hp hodd a b, h, mul_pow, ← pow_mul]
  ring

end GaloisGroups
