/-
The prime-factor bounds adapt Patrick Stevens and Bolton Bailey's proof in
Mathlib.NumberTheory.Bertrand, distributed under Apache-2.0.
-/
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace A394906

open scoped BigOperators
open Nat

/-- Erdős's binomial argument, allowing the exceptional prime `2*n-1`. -/
private theorem central_le_with_one_exception (n : Nat) (hn : 4 ≤ n)
    (none : ∀ p : Nat, p.Prime → n < p → 2 * n - 2 < p) :
    n.centralBinom ≤ (2 * n) ^ (Nat.sqrt (2 * n) + 1) * 4 ^ (2 * n / 3) := by
  let small := Finset.range (2 * n / 3 + 1)
  let exceptional := 2 * n - 1
  let f (p : Nat) := p ^ n.centralBinom.factorization p
  have hd : 2 * n / 3 < exceptional := by dsimp [exceptional]; omega
  have heSmall : exceptional ∉ small := by simpa [small] using hd
  have hprod : n.centralBinom = f exceptional * ∏ p ∈ small, f p := by
    rw [← n.prod_pow_factorization_centralBinom, ← Finset.prod_insert heSmall]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp [exceptional]
      · simp only [small, Finset.mem_range] at hp ⊢
        omega
    · intro p hp hp'
      have hne : p ≠ exceptional := fun he => hp' (Finset.mem_insert.mpr (Or.inl he))
      have hnotSmall : p ∉ small := fun he => hp' (Finset.mem_insert.mpr (Or.inr he))
      have hbig : 2 * n < 3 * p := by
        simp only [small, Finset.mem_range] at hnotSmall
        omega
      by_cases hprime : p.Prime
      · have hpn : p ≤ n := by
          by_contra h
          have hhigh := none p hprime (by omega)
          have hle := Finset.mem_range.mp hp
          have hne' : p ≠ 2 * n - 1 := hne
          have he : p = 2 * n := by omega
          exact Nat.not_prime_mul (by decide : 2 ≠ 1) (by omega : n ≠ 1) (he ▸ hprime)
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn hbig]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hprime]
  have hsmall : (∏ p ∈ small, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let primes := small.filter Nat.Prime
    have hpr : (∏ p ∈ primes, f p) = ∏ p ∈ small, f p := by
      refine Finset.prod_filter_of_ne ?_
      intro p _ hp
      by_contra hnP
      exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hnP])
    rw [← hpr, ← Finset.prod_filter_mul_prod_filter_not primes (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · have hnpos : 0 < 2 * n := by omega
      refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le hnpos
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hnpos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨him, hsqrt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp him).2.one_lt.le, hsqrt⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp', hs⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp hp').2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hex : f exceptional ≤ 2 * n := pow_factorization_choose_le (by omega : 0 < 2 * n)
  rw [hprod]
  calc
    _ ≤ (2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) := Nat.mul_le_mul hex hsmall
    _ = _ := by rw [← Nat.mul_assoc, Nat.pow_succ']

private theorem dyadic (m : Nat) (hm : 64 ≤ m) : (m + 1) ^ 2 ≤ 2 ^ (m / 4) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hf : m < 68
    · interval_cases m <;> decide
    · let t := m - 4
      have ht : 64 ≤ t := by dsimp [t]; omega
      have htlt : t < m := by dsimp [t]; omega
      have hpow := ih t htlt ht
      have hsq : (t + 5) ^ 2 ≤ 2 * (t + 1) ^ 2 := by
        have hsmall : 16 ≤ t + 1 := by omega
        have hmul := Nat.mul_le_mul_left (t + 1) (show 9 ≤ t + 1 by omega)
        nlinarith only [hsmall, hmul]
      have hmEq : m + 1 = t + 5 := by dsimp [t]; omega
      have hquot : m / 4 = t / 4 + 1 := by dsimp [t]; omega
      rw [hmEq, hquot]
      calc
        _ ≤ 2 * (t + 1) ^ 2 := hsq
        _ ≤ 2 * 2 ^ (t / 4) := Nat.mul_le_mul_left 2 hpow
        _ = _ := Nat.pow_succ'.symm

private theorem large_inequality (n : Nat) (hn : 2048 ≤ n) :
    n * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * 4 ^ (2 * n / 3)) ≤ 4 ^ n := by
  let m := Nat.sqrt (2 * n)
  have hm : 64 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hs : m * m ≤ 2 * n := Nat.sqrt_le _
  have hpow : 2 * n ≤ 2 ^ (m / 4) := by
    exact (Nat.lt_succ_sqrt (2 * n)).le.trans (by simpa [pow_two, Nat.succ_eq_add_one] using dyadic m hm)
  have hprod := Nat.mul_le_mul_right (m + 2) (Nat.div_mul_le_self m 4)
  have hprod' := Nat.mul_le_mul_left m (show 3 * (m + 2) ≤ 4 * m by omega)
  have hexp : 3 * ((m / 4) * (m + 2)) ≤ m * m := by nlinarith only [hprod, hprod']
  have hfinal : (m / 4) * (m + 2) + 2 * (2 * n / 3) ≤ 2 * n := by omega
  change n * ((2 * n) ^ (m + 1) * 4 ^ (2 * n / 3)) ≤ 4 ^ n
  calc
    _ ≤ (2 * n) ^ (m + 2) * 4 ^ (2 * n / 3) := by
      rw [← Nat.mul_assoc, show (2 * n) ^ (m + 2) = (2 * n) * (2 * n) ^ (m + 1) from Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ (2 ^ (m / 4)) ^ (m + 2) * 4 ^ (2 * n / 3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpow _)
    _ ≤ 4 ^ n := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_add, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) hfinal

private theorem next_small {n p q : Nat} (hp : p.Prime) (hle : p + 2 ≤ 2 * q)
    (more : n < q → ∃ p : Nat, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n)
    (h : n < p) : ∃ p : Nat, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  by_cases hl : n < q
  · exact more hl
  · exact ⟨p, hp, h, by omega⟩

/-- For `n ≥ 4`, Bertrand's interval still contains a prime after omitting `2*n-1`. -/
theorem shortened_bertrand (n : Nat) (hn : 4 ≤ n) :
    ∃ p : Nat, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  by_cases h : 2048 ≤ n
  · by_contra H
    have hno (p : Nat) (hp : p.Prime) (hpn : n < p) : 2 * n - 2 < p := by
      by_contra hq
      exact H ⟨p, hp, hpn, by omega⟩
    have hupper := central_le_with_one_exception n hn hno
    have hlow := Nat.four_pow_lt_mul_centralBinom n hn
    exact (not_lt_of_ge ((Nat.mul_le_mul_left n hupper).trans (large_inequality n h))) hlow
  · have hn' : n < 3511 := by omega
    revert hn'
    refine next_small (q := 1759) (by norm_num) (by decide) ?_
    refine next_small (q := 883) (by norm_num) (by decide) ?_
    refine next_small (q := 443) (by norm_num) (by decide) ?_
    refine next_small (q := 223) (by norm_num) (by decide) ?_
    refine next_small (q := 113) (by norm_num) (by decide) ?_
    refine next_small (q := 59) (by norm_num) (by decide) ?_
    refine next_small (q := 31) (by norm_num) (by decide) ?_
    refine next_small (q := 19) (by norm_num) (by decide) ?_
    refine next_small (q := 11) (by norm_num) (by decide) ?_
    refine next_small (q := 7) (by norm_num) (by decide) ?_
    refine next_small (q := 5) (by norm_num) (by decide) ?_
    intro h5
    exact ⟨5, by decide, h5, by omega⟩

#print axioms shortened_bertrand

end A394906
