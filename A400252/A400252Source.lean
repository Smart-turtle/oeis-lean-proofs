import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace A400252Source

open Finset
noncomputable section

private abbrev primeAt := Nat.nth Nat.Prime
private theorem primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

/-- A276086: use the primorial-base digits of n as exponents of successive primes. -/
def encoded (n : ℕ) : ℕ :=
  ∏ i ∈ range (n+1), (primeAt i) ^ ((n / ∏ j ∈ range i, primeAt j) % primeAt i)

/-- Past the finite product all mixed-radix digits are zero. -/
theorem trailing_digits_zero {n i : ℕ} (hi : n < i) :
    (n / ∏ j ∈ range i, primeAt j) % primeAt i = 0 := by
  have bound : ∀ k, k+1 ≤ ∏ j ∈ range k, primeAt j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ]
      have key := Nat.mul_le_mul ih (primeAt_prime k).two_le
      omega
  rw [Nat.div_eq_of_lt (by have := bound i; omega)]
  simp

private theorem encoded_ne (n : ℕ) : encoded n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (primeAt_prime i).ne_zero

theorem valuation_encoded (n : ℕ) : (encoded n).factorization 2 = n % 2 := by
  unfold encoded
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (primeAt_prime i).ne_zero)]
  rw [Finset.sum_eq_single 0]
  · simp [primeAt, Nat.prime_two.factorization_self]
  · intro i _ hi
    have hne : primeAt i ≠ 2 := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne hi
    simp [(primeAt_prime i).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hne)]
  · simp

/-- A349394: the prime power p^(k+1) has weight p^k; other arguments have weight zero. -/
def weight (d : ℕ) : ℕ :=
  if IsPrimePow d then d / d.minFac else 0

/-- A380459 in the divisor-product form of its OEIS definition. -/
def productSequence (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, (encoded (n/d)) ^ weight d

def original (n : ℕ) := (productSequence n).factorization 2

private theorem weight_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weight (p^(k+1)) = p^k := by
  have h : IsPrimePow (p^(k+1)) := ⟨p,k+1,hp.prime,by omega,rfl⟩
  rw [weight, if_pos h, hp.pow_minFac (by omega), pow_succ, Nat.mul_div_cancel _ hp.pos]

private theorem reindex {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℕ) :
    (∑ d ∈ n.divisors, weight d * f d) =
      ∑ p ∈ n.primeFactors, ∑ k ∈ range (n.factorization p), p^k * f (p^(k+1)) := by
  classical
  trans ∑ d ∈ n.divisors.filter IsPrimePow, weight d * f d
  · rw [Finset.sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : IsPrimePow d <;> simp [h, weight]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun (u : Σ _ : ℕ, ℕ) _ => u.1^(u.2+1)) ?_ ?_ ?_ ?_
  · rintro ⟨p,k⟩ hu
    obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp hu
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hp'.pow_dvd_iff_le_factorization hn).mpr (Finset.mem_range.mp hk), hn⟩,
      ⟨p,k+1,hp'.prime,by omega,rfl⟩⟩
  · rintro ⟨p,k⟩ hu ⟨q,j⟩ hv he
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hu).1
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hv).1
    change p^(k+1) = q^(j+1) at he
    obtain ⟨rfl,h⟩ := Nat.Prime.pow_inj' hp hq (by omega) (by omega) he
    have : k=j := by omega
    subst j
    rfl
  · intro d hd
    obtain ⟨hdiv,hpp⟩ := Finset.mem_filter.mp hd
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hpow := (Nat.mem_divisors.mp hdiv).1
    exact ⟨⟨p,k⟩,Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
      (dvd_pow_self p (by omega : k+1 ≠ 0)).trans hpow,hn⟩,
      Finset.mem_range.mpr ((hp.pow_dvd_iff_le_factorization hn).mp hpow)⟩,rfl⟩
  · rintro ⟨p,k⟩ hu
    exact congrArg (· * f (p^(k+1))) (weight_pow (Nat.prime_of_mem_primeFactors
      (Finset.mem_sigma.mp hu).1) k).symm

theorem expanded {n : ℕ} (hn : n ≠ 0) :
    original n = ∑ p ∈ n.primeFactors, ∑ k ∈ range (n.factorization p),
      p^k * ((n / p^(k+1)) % 2) := by
  unfold original productSequence
  rw [Nat.factorization_prod_apply (fun d _ => pow_ne_zero _ (encoded_ne _))]
  simpa [Nat.factorization_pow, Finsupp.smul_apply, valuation_encoded] using
    reindex hn (fun d => (n/d)%2)

private theorem geom (p k : ℕ) (hp : 1 < p) :
    (∑ i ∈ range k, p^i) = (p^k-1)/(p-1) := by
  rw [← geom_sum_mul_of_one_le hp.le k, Nat.mul_div_cancel _ (by omega)]

theorem closed {n : ℕ} (hn : n ≠ 0) :
    original n = if 2 ∣ n then 2 ^ n.factorization 2 / 2
      else ∑ p ∈ n.primeFactors, (p^n.factorization p-1)/(p-1) := by
  rw [expanded hn]
  split_ifs with he
  · have hv := Nat.prime_two.factorization_pos_of_dvd hn he
    obtain ⟨v,hv'⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    rw [Finset.sum_eq_single 2]
    · rw [hv', Finset.sum_range_succ]
      have hm : (n/2^(v+1))%2 = 1 := by
        have hno := Nat.not_dvd_ordCompl Nat.prime_two hn
        change ¬2 ∣ n / 2 ^ n.factorization 2 at hno
        rw [hv'] at hno
        exact (Nat.mod_two_eq_zero_or_one _).resolve_left
          (fun h => hno ((Nat.dvd_iff_mod_eq_zero).mpr h))
      rw [hm, mul_one, pow_succ, Nat.mul_div_cancel _ (by decide)]
      suffices (∑ k ∈ range v, 2 ^ k * (n / 2 ^ (k + 1) % 2)) = 0 by omega
      apply sum_eq_zero
      intro k hk
      have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr
        (show k+2 ≤ n.factorization 2 by have := mem_range.mp hk; omega)
      rw [pow_succ] at hd
      have htwo : 2 ∣ n / 2^(k+1) := by
        obtain ⟨t,ht⟩ := hd
        rw [ht, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
        exact dvd_mul_right _ _
      simp [Nat.mod_eq_zero_of_dvd htwo]
    · intro p hp hne
      apply sum_eq_zero
      intro k hk
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := (hp'.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp hk)
      have hpodd : ¬ 2 ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp h).symm
      have he' : 2 ∣ n / p^(k+1) := by
        have ht : 2 ∣ n/p^(k+1) * p^(k+1) := by simpa [Nat.div_mul_cancel hd] using he
        exact (Nat.prime_two.dvd_mul.mp ht).resolve_right (fun h => hpodd (Nat.prime_two.dvd_of_dvd_pow h))
      simp [Nat.mod_eq_zero_of_dvd he']
    · intro h
      exact False.elim (h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hn⟩))
  · apply sum_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [← geom p _ hp'.one_lt]
    apply sum_congr rfl
    intro k hk
    have hd := (hp'.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp hk)
    have hno : ¬ 2 ∣ n / p^(k+1) := fun h => he (h.trans (Nat.div_dvd_of_dvd hd))
    rw [(Nat.mod_two_eq_zero_or_one _).resolve_left
      (fun h => hno ((Nat.dvd_iff_mod_eq_zero).mpr h)), mul_one]

end
end A400252Source
