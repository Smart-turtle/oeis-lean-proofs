import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset

namespace A400252

def value (n : Nat) : Nat :=
  if 2 ∣ n then (2 ^ n.factorization 2) / 2
  else ∑ p ∈ n.primeFactors, (p ^ n.factorization p - 1) / (p - 1)

def Record (n : Nat) : Prop :=
  0 < n ∧ ∀ m, 0 < m → m < n → value m < value n

private theorem sum_sub_one_le_prod (s : Finset Nat) (f : Nat → Nat)
    (hf : ∀ p ∈ s, 1 ≤ f p) :
    ∑ p ∈ s, (f p - 1) ≤ (∏ p ∈ s, f p) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hs (q) (hq : q ∈ s) : 1 ≤ f q := hf q (mem_insert_of_mem hq)
    have ha := hf p (mem_insert_self p s)
    have hb := Finset.one_le_prod' hs
    have hc := ih hs
    let a := f p
    let b := ∏ q ∈ s, f q
    change (a - 1) + ∑ q ∈ s, (f q - 1) ≤ a * b - 1
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    change _ ≤ b - 1 at hc
    let u := a - 1
    let v := b - 1
    have hu : u + 1 = a := by unfold u; omega
    have hv : v + 1 = b := by unfold v; omega
    have hab : a * b = (u + 1) * (v + 1) := by rw [hu, hv]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hab
    omega

private theorem primePower_pos {n p : Nat} (hp : p ∈ n.primeFactors) :
    1 < p ^ n.factorization p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have he : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  exact one_lt_pow' pp.one_lt he

private theorem term_bound {n p k : Nat} (hk : k ≤ p - 1) :
    k * ((p ^ n.factorization p - 1) / (p - 1)) ≤ p ^ n.factorization p - 1 := by
  calc
    _ ≤ (p - 1) * ((p ^ n.factorization p - 1) / (p - 1)) := Nat.mul_le_mul_right _ hk
    _ ≤ _ := Nat.mul_div_le _ _

private theorem prime_ge_three {n p : Nat} (ho : ¬2 ∣ n) (hp : p ∈ n.primeFactors) :
    3 ≤ p := by
  have hpt := (Nat.prime_of_mem_primeFactors hp).two_le
  have hne : p ≠ 2 := fun h => ho (h ▸ Nat.dvd_of_mem_primeFactors hp)
  omega

private theorem odd_half_bound {n : Nat} (hn : 0 < n) (ho : ¬2 ∣ n) :
    2 * value n ≤ n - 1 := by
  unfold value
  rw [if_neg ho, Finset.mul_sum]
  have hsum := sum_sub_one_le_prod n.primeFactors (fun p => p ^ n.factorization p)
    (fun _ hp => (primePower_pos hp).le)
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hsum
  exact (Finset.sum_le_sum fun p hp => term_bound (by have := prime_ge_three ho hp; omega)).trans hsum

private theorem four_bound_two_factors {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    2 * ((a - 1) + (b - 1)) ≤ a * b := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  rw [show u + 2 - 1 = u + 1 by omega, show v + 2 - 1 = v + 1 by omega]
  nlinarith

private theorem odd_quarter_bound {n : Nat} (hn : 0 < n) (ho : ¬2 ∣ n)
    (hthree : ¬ ∃ k, n = 3 ^ k) : 4 * value n ≤ n := by
  let s := n.primeFactors
  let f (p : Nat) := p ^ n.factorization p
  let g (p : Nat) := (f p - 1) / (p - 1)
  have hp : ∏ p ∈ s, f p = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hv : value n = ∑ p ∈ s, g p := if_neg ho
  by_cases he : s = ∅
  · simp [hv, he]
  obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let t := s.erase p
  have hpt : p ∉ t := Finset.notMem_erase _ _
  have hrec : insert p t = s := Finset.insert_erase hpS
  have hprod : f p * (∏ q ∈ t, f q) = n := by
    rw [← Finset.prod_insert hpt, hrec, hp]
  have hf : ∀ q ∈ t, 1 < f q := fun q hq => primePower_pos (Finset.mem_of_mem_erase hq)
  by_cases ht : t = ∅
  · have hfp : f p = n := by simpa [ht] using hprod
    have hne3 : p ≠ 3 := by
      intro h
      exact hthree ⟨n.factorization p, by simpa [f, h] using hfp.symm⟩
    have hge := prime_ge_three ho hpS
    have hne4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ Nat.prime_of_mem_primeFactors hpS)
    rw [hv, ← hrec, ht, show insert p (∅ : Finset Nat) = {p} by ext q; simp,
      Finset.sum_singleton]
    have hterm : 4 * g p ≤ f p - 1 := term_bound (by omega)
    omega
  · have hsum := sum_sub_one_le_prod t f (fun q hq => (hf q hq).le)
    have htprod : 1 < ∏ q ∈ t, f q := by
      obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr ht
      have hqsum : f q - 1 ≤ ∑ q ∈ t, (f q - 1) :=
        Finset.single_le_sum (fun a _ => Nat.zero_le (f a - 1)) hq
      have hfq := hf q hq
      omega
    have htbound : 2 * (∑ q ∈ t, g q) ≤ (∏ q ∈ t, f q) - 1 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq => ?_).trans hsum
      exact term_bound (by have := prime_ge_three ho (Finset.mem_of_mem_erase hq); omega)
    have hsingle : 2 * g p ≤ f p - 1 :=
      term_bound (by have := prime_ge_three ho hpS; omega)
    rw [hv, ← hrec, Finset.sum_insert hpt]
    have hpPos : 1 < f p := primePower_pos hpS
    have hfBound := four_bound_two_factors hpPos htprod
    rw [hprod] at hfBound
    omega

private theorem le_half {n : Nat} (hn : 0 < n) : value n ≤ n / 2 := by
  by_cases h : 2 ∣ n
  · rw [value, if_pos h]
    exact Nat.div_le_div_right (Nat.ordProj_le 2 hn.ne')
  · have := odd_half_bound hn h
    omega

private theorem value_two_pow (k : Nat) : value (2 ^ k) = (2 ^ k) / 2 := by
  cases k with
  | zero => simp [value]
  | succ k =>
    have hd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    rw [value, if_pos hd, Nat.factorization_pow_self Nat.prime_two]

private theorem value_three_pow (k : Nat) : value (3 ^ k) = (3 ^ k) / 2 := by
  have ho : Odd (3 ^ k) := (by decide : Odd (3 : Nat)).pow
  have h := Nat.not_even_iff_odd.mpr ho
  have hn : ¬2 ∣ 3 ^ k := by simpa [even_iff_two_dvd] using h
  cases k with
  | zero => simp [value]
  | succ k =>
    rw [value, if_neg hn, Nat.primeFactors_prime_pow (by omega) (by decide : Nat.Prime 3),
      Finset.sum_singleton, Nat.factorization_pow_self Nat.prime_three]
    obtain ⟨m,hm⟩ := ho
    omega

private theorem no_record_even_nonpower {n : Nat} (hn : 0 < n) (he : 2 ∣ n)
    (hpow : ¬ ∃ k, n = 2 ^ k) : ¬ Record n := by
  let m := 2 ^ n.factorization 2
  have hm : 0 < m := by unfold m; exact Nat.pow_pos (by decide)
  have hlt : m < n :=
    lt_of_le_of_ne (Nat.ordProj_le 2 hn.ne') (fun eq => hpow ⟨_, eq.symm⟩)
  intro h
  have hval := h.2 m hm hlt
  rw [show value m = m / 2 from value_two_pow _, value, if_pos he] at hval
  exact (Nat.lt_irrefl _) hval

private theorem no_record_odd_nonthree {n : Nat} (hn : 0 < n) (ho : ¬2 ∣ n)
    (hpow : ¬ ∃ k, n = 3 ^ k) : ¬ Record n := by
  let k := Nat.log 2 n
  have hl : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hu : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn1 : n ≠ 1 := fun eq => hpow ⟨0, eq⟩
  have hk : k ≠ 0 := by intro eq; rw [eq] at hu; omega
  have htwo : 2 ∣ 2 ^ k := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hj, pow_succ]
    exact dvd_mul_left _ _
  have hlt : 2 ^ k < n := lt_of_le_of_ne hl (fun eq => ho (eq ▸ htwo))
  have hq := odd_quarter_bound hn ho hpow
  have hs : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [pow_succ, Nat.mul_comm]
  have hmod := Nat.mod_eq_zero_of_dvd htwo
  intro h
  have hval := h.2 (2 ^ k) (Nat.pow_pos (by decide)) hlt
  rw [value_two_pow] at hval
  omega

private theorem even_value_lt_half {m : Nat} (hm : 0 < m) (he : 2 ∣ m)
    (hpow : ¬ ∃ k, m = 2 ^ k) : value m < m / 2 := by
  have hlt : 2 ^ m.factorization 2 < m :=
    lt_of_le_of_ne (Nat.ordProj_le 2 hm.ne') (fun eq => hpow ⟨_, eq.symm⟩)
  have hmOdd := Nat.mod_eq_zero_of_dvd he
  rw [value, if_pos he]
  omega

private theorem three_pow_mod_four (k : Nat) :
    3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases he : k % 2 = 0
    · have hs : (k + 1) % 2 ≠ 0 := by omega
      simp [Nat.pow_succ, Nat.mul_mod, ih, he, hs]
    · have hs : (k + 1) % 2 = 0 := by omega
      simp [Nat.pow_succ, Nat.mul_mod, ih, he, hs]

private theorem four_dvd_two_pow {n k : Nat} (hp : n = 2 ^ k) (hn : 4 ≤ n) :
    4 ∣ n := by
  have hk : 2 ≤ k := by
    by_contra h
    have h0 : k = 0 ∨ k = 1 := by omega
    rcases h0 with rfl | rfl <;> omega
  obtain ⟨z, hz⟩ : ∃ z, k = 2 + z := ⟨k - 2, by omega⟩
  rw [hp, hz, pow_add, show 2 ^ 2 = 4 by decide]
  exact dvd_mul_right _ _

private theorem three_pow_two_pow_add_one {i j : Nat} (h : 3 ^ j = 2 ^ i + 1) :
    3 ^ j = 3 ∨ 3 ^ j = 9 := by
  have hi : i ≠ 0 := by
    intro hi
    rw [hi] at h
    exact (by decide : ¬ Odd (2 ^ 0 + 1 : Nat)) (h ▸ (by decide : Odd (3 : Nat)).pow)
  by_cases hi1 : i = 1
  · left
    simpa [hi1] using h
  have hi2 : 2 ≤ i := by omega
  have hdiv := four_dvd_two_pow (rfl : 2 ^ i = 2 ^ i)
    (show 4 ≤ 2 ^ i from Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hi2)
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hmod := three_pow_mod_four j
  rw [h] at hmod
  have hje : j % 2 = 0 := by split at hmod <;> omega
  let u : Nat := 3 ^ (j / 2)
  have hu : 0 < u := Nat.pow_pos (show 0 < (3 : Nat) by decide)
  have hprod : u * u = 2 ^ i + 1 := by
    change (3 ^ (j / 2)) * (3 ^ (j / 2)) = _
    rw [← pow_add, show j / 2 + j / 2 = j by omega, h]
  have hu3 : u ≤ 3 := by
    by_contra hx
    have hfactor : (u - 1) * (u + 1) = 2 ^ i := by
      have hu' : u - 1 + 1 = u := by omega
      have he : (u - 1 + 1) * (u + 1) = u * (u + 1) := by rw [hu']
      have hright : u * (u + 1) = (2 ^ i + 1) + u := by
        rw [Nat.mul_add, Nat.mul_one, hprod]
      rw [Nat.add_mul, Nat.one_mul, hright] at he
      omega
    have hd₁ : u - 1 ∣ 2 ^ i := hfactor ▸ dvd_mul_right _ _
    have hd₂ : u + 1 ∣ 2 ^ i := hfactor ▸ dvd_mul_left _ _
    obtain ⟨k₁, _, h₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₁
    obtain ⟨k₂, _, h₂⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₂
    have huOdd : Odd u := (by decide : Odd (3 : Nat)).pow
    obtain ⟨a, ha⟩ := huOdd
    have hl : 4 ≤ u - 1 := by omega
    have hD₁ := four_dvd_two_pow h₁ hl
    have hD₂ := four_dvd_two_pow h₂ (by omega)
    omega
  obtain ⟨a, ha⟩ : Odd u := (by decide : Odd (3 : Nat)).pow
  have huEither : u = 1 ∨ u = 3 := by omega
  rcases huEither with he | he
  · simp [he] at hprod
  · right
    rw [he] at hprod
    omega

private theorem record_two_pow (k : Nat) : Record (2 ^ k) := by
  refine ⟨Nat.pow_pos (by decide), ?_⟩
  intro m hm hlt
  cases k with
  | zero => simp at hlt; omega
  | succ k =>
    have hd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have hzero := Nat.mod_eq_zero_of_dvd hd
    have hhalf := le_half hm
    rw [value_two_pow]
    omega

private theorem record_three_pow (k : Nat) (h3 : 3 ^ k ≠ 3)
    (h9 : 3 ^ k ≠ 9) : Record (3 ^ k) := by
  refine ⟨Nat.pow_pos (by decide), ?_⟩
  intro m hm hlt
  rw [value_three_pow]
  have hhalf := le_half hm
  by_cases hlt' : m + 1 < 3 ^ k
  · omega
  · have hnext : 3 ^ k = m + 1 := by omega
    obtain ⟨a,ha⟩ : Odd (3 ^ k) := (by decide : Odd (3 : Nat)).pow
    have he : 2 ∣ m := ⟨a, by omega⟩
    have hpow : ¬ ∃ t, m = 2 ^ t := by
      rintro ⟨t,rfl⟩
      exact (three_pow_two_pow_add_one hnext).elim h3 h9
    have hsmall := even_value_lt_half hm he hpow
    omega

private theorem not_record_three : ¬ Record 3 := by
  intro hr
  have h := hr.2 2 (by decide) (by decide)
  change value (2 ^ 1) < value (3 ^ 1) at h
  rw [value_two_pow, value_three_pow] at h
  omega

private theorem not_record_nine : ¬ Record 9 := by
  intro hr
  have h := hr.2 8 (by decide) (by decide)
  change value (2 ^ 3) < value (3 ^ 2) at h
  rw [value_two_pow, value_three_pow] at h
  omega

/-- The strict records for A400252 are exactly the powers of two and three,
with the two positions 3 and 9 omitted. -/
theorem record_iff (n : Nat) :
    Record n ↔ ((∃ k, n = 2 ^ k) ∨ (∃ k, n = 3 ^ k)) ∧ n ≠ 3 ∧ n ≠ 9 := by
  constructor
  · intro h
    have h3 : n ≠ 3 := fun e => not_record_three (e ▸ h)
    have h9 : n ≠ 9 := fun e => not_record_nine (e ▸ h)
    refine ⟨?_,h3,h9⟩
    by_cases he : 2 ∣ n
    · left
      by_contra hn
      exact no_record_even_nonpower h.1 he hn h
    · right
      by_contra hn
      exact no_record_odd_nonthree h.1 he hn h
  · rintro ⟨⟨k,rfl⟩ | ⟨k,rfl⟩, h3, h9⟩
    · exact record_two_pow k
    · exact record_three_pow k h3 h9

#print axioms record_iff

end A400252
