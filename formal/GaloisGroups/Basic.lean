import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic

/-!
# GaloisGroups.Basic

Core definitions and structural lemmas for the parametric trinomial family
`f(x) = x^n + a * x^k + b` over `ℤ`, with a focus on the Kummer–cyclotomic
family `x^(2p) + a * x^p + b` satisfying `a^2 - 4b = p^* * m^2`.
-/

namespace GaloisGroups

open Polynomial

/-- The parametric integer trinomial `x^n + a * x^k + b`. -/
noncomputable def trinomial (n k : ℕ) (a b : ℤ) : ℤ[X] :=
  X ^ n + C a * X ^ k + C b

lemma trinomial_eq_add (n k : ℕ) (a b : ℤ) :
    trinomial n k a b = X ^ n + (C a * X ^ k + C b) := by
  unfold trinomial
  ring

private lemma tail_natDegree_le (k : ℕ) (a b : ℤ) :
    (C a * X ^ k + C b).natDegree ≤ k := by
  calc
    (C a * X ^ k + C b).natDegree
        ≤ max (C a * X ^ k).natDegree (C b).natDegree := natDegree_add_le _ _
    _ ≤ max k 0 := by
        apply max_le_max
        · exact natDegree_C_mul_X_pow_le a k
        · simp
    _ = k := max_eq_left (Nat.zero_le k)

/-- For `k < n`, the trinomial `x^n + a*x^k + b` has `natDegree` equal to `n`. -/
theorem trinomial_natDegree {n k : ℕ} (hkn : k < n) (a b : ℤ) :
    (trinomial n k a b).natDegree = n := by
  rw [trinomial_eq_add]
  have hlt : (C a * X ^ k + C b).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (tail_natDegree_le k a b) hkn
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- For `k < n`, the trinomial `x^n + a*x^k + b` is monic. -/
theorem trinomial_monic {n k : ℕ} (hkn : k < n) (a b : ℤ) :
    (trinomial n k a b).Monic := by
  rw [trinomial_eq_add]
  apply Polynomial.Monic.add_of_left (monic_X_pow n)
  have hlt : (C a * X ^ k + C b).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (tail_natDegree_le k a b) hkn
  exact degree_lt_degree hlt

/-- Explicit coefficient formula for `trinomial n k a b`. -/
lemma trinomial_coeff (n k : ℕ) (a b : ℤ) (i : ℕ) :
    (trinomial n k a b).coeff i =
      (if i = n then 1 else 0) + (if i = k then a else 0) + (if i = 0 then b else 0) := by
  unfold trinomial
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]

lemma trinomial_coeff_zero {n k : ℕ} (hk : 0 < k) (hkn : k < n) (a b : ℤ) :
    (trinomial n k a b).coeff 0 = b := by
  have hn0 : (0 : ℕ) ≠ n := ne_of_lt (lt_trans hk hkn)
  have hk0 : (0 : ℕ) ≠ k := ne_of_lt hk
  rw [trinomial_coeff n k a b 0]
  simp [hn0, hk0]

/-- Formal derivative of `x^n + a*x^k + b`. -/
theorem trinomial_derivative (n k : ℕ) (a b : ℤ) :
    derivative (trinomial n k a b) =
      C (n : ℤ) * X ^ (n - 1) + C (a * (k : ℤ)) * X ^ (k - 1) := by
  unfold trinomial
  simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_C, add_zero,
    map_natCast, mul_assoc, map_mul]

/-- Eisenstein irreducibility over `ℤ` for `trinomial n k a b`. -/
theorem trinomial_irreducible_eisenstein {n k p : ℕ} (hp : Nat.Prime p)
    (hk : 0 < k) (hkn : k < n) {a b : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hb2 : ¬ ((p : ℤ) ^ 2 ∣ b)) :
    Irreducible (trinomial n k a b) := by
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_prime_int.ne_zero).mpr hp_prime_int
  have hmonic : (trinomial n k a b).Monic := trinomial_monic hkn a b
  have hdeg_nat : (trinomial n k a b).natDegree = n := trinomial_natDegree hkn a b
  have hn_pos : 0 < n := lt_trans hk hkn
  apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime
  · rw [hmonic.leadingCoeff]
    exact hP_prime.ne_top ∘ (Ideal.eq_top_iff_one P).mpr
  · intro i hi
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg_nat] at hi
    have hi_lt : i < n := by exact_mod_cast hi
    rw [trinomial_coeff n k a b i]
    have hin : i ≠ n := ne_of_lt hi_lt
    simp only [hin, ↓reduceIte, zero_add]
    apply P.add_mem
    · split_ifs
      · exact Ideal.mem_span_singleton.mpr ha
      · exact P.zero_mem
    · split_ifs
      · exact Ideal.mem_span_singleton.mpr hb
      · exact P.zero_mem
  · rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg_nat]
    exact_mod_cast hn_pos
  · rw [trinomial_coeff_zero hk hkn a b]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hb2
  · exact hmonic.isPrimitive

/-!
## Kummer–Cyclotomic Family Helpers (`a^2 - 4b = p^* * m^2`)
-/

/-- The fundamental quadratic discriminant `p^* = (-1)^((p-1)/2) * p` for an odd prime `p`. -/
def pStar (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

/-- For every odd prime `p`, `p^* ≡ 1 (mod 4)`. -/
lemma pStar_mod_four {p : ℕ} (hodd : p % 2 = 1) : pStar p % 4 = 1 := by
  unfold pStar
  split_ifs with h
  · omega
  · omega

/-- For any odd prime `p`, `p ∣ pStar p` and `¬ (p^2 ∣ pStar p)`. -/
lemma p_dvd_pStar (p : ℕ) : (p : ℤ) ∣ pStar p := by
  unfold pStar
  split_ifs <;> simp

lemma not_p_sq_dvd_pStar {p : ℕ} (hp : Nat.Prime p) : ¬ ((p : ℤ) ^ 2 ∣ pStar p) := by
  have hp2 : 2 ≤ p := hp.two_le
  unfold pStar
  intro h
  split_ifs at h
  · rcases h with ⟨c, hc⟩
    have : (p : ℤ) * (p * c - 1) = 0 := by linarith
    have hp0 : (p : ℤ) ≠ 0 := by positivity
    have hpc : (p : ℤ) * c = 1 := by
      rcases mul_eq_zero.mp this with h1 | h2
      · exact absurd h1 hp0
      · linarith
    have hdvd : (p : ℤ) ∣ 1 := ⟨c, hpc.symm⟩
    have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    omega
  · rcases h with ⟨c, hc⟩
    have : (p : ℤ) * (p * c + 1) = 0 := by linarith
    have hp0 : (p : ℤ) ≠ 0 := by positivity
    have hpc : (p : ℤ) * (-c) = 1 := by
      rcases mul_eq_zero.mp this with h1 | h2
      · exact absurd h1 hp0
      · linarith
    have hdvd : (p : ℤ) ∣ 1 := ⟨-c, hpc.symm⟩
    have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    omega

/-- Parity constraint: `a^2 - 4b = p^* * m^2` forces `a ≡ m (mod 2)`. -/
lemma kummer_parity {p : ℕ} (hodd : p % 2 = 1) {a b m : ℤ}
    (h : a ^ 2 - 4 * b = pStar p * m ^ 2) : (a - m) % 2 = 0 := by
  have hp4 : pStar p % 4 = 1 := pStar_mod_four hodd
  have hps2 : pStar p % 2 = 1 := by omega
  have ha_def : a = 2 * (a / 2) + a % 2 := by omega
  have hm_def : m = 2 * (m / 2) + m % 2 := by omega
  have hp_def : pStar p = 2 * (pStar p / 2) + 1 := by omega
  have ha_sq : a ^ 2 % 2 = (a % 2) ^ 2 % 2 := by
    have : a ^ 2 = 2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) * (a % 2)) + (a % 2) ^ 2 := by
      conv_lhs => rw [ha_def]
      ring
    rw [this]; omega
  have hm_sq : m ^ 2 % 2 = (m % 2) ^ 2 % 2 := by
    have : m ^ 2 = 2 * (2 * (m / 2) ^ 2 + 2 * (m / 2) * (m % 2)) + (m % 2) ^ 2 := by
      conv_lhs => rw [hm_def]
      ring
    rw [this]; omega
  have hmod2 : (a ^ 2 - 4 * b) % 2 = (pStar p * m ^ 2) % 2 := congrArg (· % 2) h
  have h1 : (a ^ 2 - 4 * b) % 2 = a ^ 2 % 2 := by omega
  have h2 : (pStar p * m ^ 2) % 2 = m ^ 2 % 2 := by
    have : pStar p * m ^ 2 = 2 * ((pStar p / 2) * m ^ 2) + m ^ 2 := by
      conv_lhs => rw [hp_def]
      ring
    rw [this]; omega
  rw [h1, h2, ha_sq, hm_sq] at hmod2
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
  · rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
    · omega
    · rw [ha0, hm1] at hmod2; norm_num at hmod2
  · rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
    · rw [ha1, hm0] at hmod2; norm_num at hmod2
    · omega

/-- Under `a^2 - 4b = p^* * m^2` (for odd prime `p`), `p ∣ a ↔ p ∣ b`. -/
lemma kummer_p_dvd_a_iff_p_dvd_b {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    {a b m : ℤ} (h : a ^ 2 - 4 * b = pStar p * m ^ 2) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pstar : (p : ℤ) ∣ pStar p * m ^ 2 := dvd_mul_of_dvd_left (p_dvd_pStar p) _
  have hp_not_2 : ¬ ((p : ℤ) ∣ 2) := by
    intro h2
    have h2' : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hp2 : 2 ≤ p := hp.two_le
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
    omega
  constructor
  · intro ha
    have h4b : (p : ℤ) ∣ 4 * b := by
      have : 4 * b = a ^ 2 - pStar p * m ^ 2 := by linarith
      rw [this]
      exact dvd_sub (dvd_pow ha two_ne_zero) hp_pstar
    have h4b' : (p : ℤ) ∣ 2 * (2 * b) := by
      convert h4b using 1; ring
    have h2b : (p : ℤ) ∣ 2 * b := (hp_int.dvd_or_dvd h4b').resolve_left hp_not_2
    exact (hp_int.dvd_or_dvd h2b).resolve_left hp_not_2
  · intro hb
    have ha2 : (p : ℤ) ∣ a ^ 2 := by
      have : a ^ 2 = 4 * b + pStar p * m ^ 2 := by linarith
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hb 4) hp_pstar
    exact hp_int.dvd_of_dvd_pow ha2

/-- Automatic Eisenstein condition: if `p ∣ a` and `p ∤ m`, then `p^2 ∤ b`. -/
lemma kummer_not_p_sq_dvd_b_of_p_dvd_a {p : ℕ} (hp : Nat.Prime p)
    {a b m : ℤ} (h : a ^ 2 - 4 * b = pStar p * m ^ 2)
    (ha : (p : ℤ) ∣ a) (hm : ¬ ((p : ℤ) ∣ m)) :
    ¬ ((p : ℤ) ^ 2 ∣ b) := by
  intro hb2
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2_rhs : (p : ℤ) ^ 2 ∣ pStar p * m ^ 2 := by
    rw [← h]
    exact dvd_sub (pow_dvd_pow_of_dvd ha 2) (dvd_mul_of_dvd_right hb2 4)
  rcases p_dvd_pStar p with ⟨u, hu⟩
  have hu_ndvd : ¬ ((p : ℤ) ∣ u) := by
    intro hpu
    apply not_p_sq_dvd_pStar hp
    rw [hu]
    rcases hpu with ⟨v, hv⟩
    exact ⟨v, by rw [hv]; ring⟩
  rw [hu] at hp2_rhs
  have hp_um2 : (p : ℤ) ∣ u * m ^ 2 := by
    rcases hp2_rhs with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    linarith
  rcases hp_int.dvd_or_dvd hp_um2 with hpu | hpm2
  · exact hu_ndvd hpu
  · exact hm (hp_int.dvd_of_dvd_pow hpm2)

/-- Eisenstein irreducibility of the Kummer–cyclotomic trinomial `x^(2p) + a*x^p + b`
whenever `p ∣ a` and `p ∤ m` (for any odd prime `p`). -/
theorem kummer_trinomial_irreducible_eisenstein {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    {a b m : ℤ} (h : a ^ 2 - 4 * b = pStar p * m ^ 2)
    (ha : (p : ℤ) ∣ a) (hm : ¬ ((p : ℤ) ∣ m)) :
    Irreducible (trinomial (2 * p) p a b) := by
  have hp_pos : 0 < p := hp.pos
  have hkn : p < 2 * p := by omega
  have hb : (p : ℤ) ∣ b := (kummer_p_dvd_a_iff_p_dvd_b hp hodd h).mp ha
  have hb2 : ¬ ((p : ℤ) ^ 2 ∣ b) := kummer_not_p_sq_dvd_b_of_p_dvd_a hp h ha hm
  exact trinomial_irreducible_eisenstein hp hp_pos hkn ha hb hb2

/-- Tier-2 monogenic norm-trigger identity: when `m = 1` and `b = ±1`, `a^2 = p^* ± 4`. -/
lemma kummer_tier2_prime_form {p : ℕ} {a b : ℤ}
    (h : a ^ 2 - 4 * b = pStar p * 1 ^ 2) (hb : b = 1 ∨ b = -1) :
    a ^ 2 = pStar p + 4 ∨ a ^ 2 = pStar p - 4 := by
  rcases hb with rfl | rfl
  · left; linarith
  · right; linarith

end GaloisGroups
