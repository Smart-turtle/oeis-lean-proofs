import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace A402837

/-- A multiplicative partition, with the one-factor partition included. -/
def Factors (n : ℕ) := {s : Multiset ℕ // (∀ d ∈ s, 1 < d) ∧ s.prod = n}

def relabel (e : ℕ ≃ ℕ) (n : ℕ) : ℕ :=
  (Finsupp.equivMapDomain e n.factorization).prod (fun p k => p ^ k)

private theorem relabel_ne_zero (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) (n : ℕ) : relabel e n ≠ 0 := by
  unfold relabel Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hmem : n.factorization (e.symm p) ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hp
  have hprime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hmem)
  exact pow_ne_zero _ (by simpa using ((he (e.symm p)).mpr hprime).ne_zero)

private theorem relabel_factorization (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) (n : ℕ) :
    (relabel e n).factorization = Finsupp.equivMapDomain e n.factorization := by
  unfold relabel
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  have hmem : n.factorization (e.symm p) ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hp
  have hprime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hmem)
  simpa using (he (e.symm p)).mpr hprime

private theorem factorization_inj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization = b.factorization) : a = b := by
  rw [← Nat.prod_factorization_pow_eq_self ha, h, Nat.prod_factorization_pow_eq_self hb]

private theorem symm_preserves_primes (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) (p : ℕ) :
    (e.symm p).Prime ↔ p.Prime := by
  simpa only [Equiv.apply_symm_apply] using (he (e.symm p)).symm

private theorem relabel_mul (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    relabel e (a * b) = relabel e a * relabel e b := by
  apply factorization_inj (relabel_ne_zero e he _)
    (mul_ne_zero (relabel_ne_zero e he _) (relabel_ne_zero e he _))
  rw [Nat.factorization_mul (relabel_ne_zero e he _) (relabel_ne_zero e he _)]
  rw [relabel_factorization e he, relabel_factorization e he, relabel_factorization e he]
  rw [Nat.factorization_mul ha hb]
  ext p
  simp [Finsupp.equivMapDomain_apply]

private theorem relabel_one (e : ℕ ≃ ℕ) : relabel e 1 = 1 := by
  simp [relabel]

private theorem relabel_inverse (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) {n : ℕ} (hn : n ≠ 0) :
    relabel e.symm (relabel e n) = n := by
  apply factorization_inj (relabel_ne_zero e.symm (symm_preserves_primes e he) _) hn
  rw [relabel_factorization e.symm (symm_preserves_primes e he), relabel_factorization e he]
  ext p
  simp [Finsupp.equivMapDomain_apply]

private theorem relabel_gt_one (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) {n : ℕ} (hn : 1 < n) :
    1 < relabel e n := by
  have h0 := relabel_ne_zero e he n
  have h1 : relabel e n ≠ 1 := by
    intro h
    have hi := relabel_inverse e he (by omega : n ≠ 0)
    rw [h, relabel_one] at hi
    omega
  omega

private theorem factors_prod_ne_zero (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 < d) :
    s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (by have := hs x (Multiset.mem_cons_self _ _); omega)
      (ih (fun d hd => hs d (Multiset.mem_cons_of_mem hd)))

private theorem relabel_prod (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 < d) :
    (s.map (relabel e)).prod = relabel e s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [relabel_one]
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have hs' : ∀ d ∈ s, 1 < d := fun d hd => hs d (Multiset.mem_cons_of_mem hd)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih hs']
    exact (relabel_mul e he (by omega) (factors_prod_ne_zero s hs')).symm

private theorem relabel_map_inverse (e : ℕ ≃ ℕ)
    (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime) (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 < d) :
    (s.map (relabel e)).map (relabel e.symm) = s := by
  rw [Multiset.map_map]
  calc
    s.map (relabel e.symm ∘ relabel e) = s.map id :=
      Multiset.map_congr rfl fun d hd => relabel_inverse e he (by have := hs d hd; omega)
    _ = s := Multiset.map_id _

/-- Relabeling prime factors preserves multiplicative partitions bijectively. -/
def factorEquiv (e : ℕ ≃ ℕ) (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime)
    {n : ℕ} (hn : n ≠ 0) : Factors n ≃ Factors (relabel e n) where
  toFun s := ⟨s.1.map (relabel e), by
    constructor
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hd
      exact relabel_gt_one e he (s.2.1 a ha)
    · rw [relabel_prod e he s.1 s.2.1, s.2.2]⟩
  invFun s := ⟨s.1.map (relabel e.symm), by
    constructor
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hd
      exact relabel_gt_one e.symm (symm_preserves_primes e he) (s.2.1 a ha)
    · rw [relabel_prod e.symm (symm_preserves_primes e he) s.1 s.2.1, s.2.2,
        relabel_inverse e he hn]⟩
  left_inv s := Subtype.ext (relabel_map_inverse e he s.1 s.2.1)
  right_inv s := by
    apply Subtype.ext
    exact relabel_map_inverse e.symm (symm_preserves_primes e he) s.1 s.2.1

theorem factor_count_relabel (e : ℕ ≃ ℕ) (he : ∀ p : ℕ, (e p).Prime ↔ p.Prime)
    {n : ℕ} (hn : n ≠ 0) : Nat.card (Factors n) = Nat.card (Factors (relabel e n)) :=
  Nat.card_congr (factorEquiv e he hn)

private theorem relabel_prime_power (e : ℕ ≃ ℕ) {p k : ℕ} (hp : p.Prime) :
    relabel e (p ^ k) = (e p) ^ k := by
  rw [relabel, hp.factorization_pow, Finsupp.equivMapDomain_single]
  simp

private theorem relabel_prime_product {ι : Type*} (e : ℕ ≃ ℕ)
    (he : ∀ x : ℕ, (e x).Prime ↔ x.Prime) (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (v : ι → ℕ) (s : Finset ι) :
    relabel e (∏ i ∈ s, p i ^ v i) = ∏ i ∈ s, e (p i) ^ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relabel_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      relabel_mul e he (pow_ne_zero _ (hp i).ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hp j).ne_zero),
      relabel_prime_power e (hp i), ih]

/-- The count depends only on the prime exponent vector, not the primes labeling its coordinates. -/
theorem factor_count_same_exponents {ι : Type*} [Fintype ι]
    (p q : ι → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp' : Function.Injective p) (hq' : Function.Injective q) (v : ι → ℕ) :
    Nat.card (Factors (∏ i, p i ^ v i)) = Nat.card (Factors (∏ i, q i ^ v i)) := by
  classical
  let p' (i : ι) : {n : ℕ // n.Prime} := ⟨p i, hp i⟩
  let q' (i : ι) : {n : ℕ // n.Prime} := ⟨q i, hq i⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p' q'
    (fun _ _ h => hp' (congrArg Subtype.val h)) (fun _ _ h => hq' (congrArg Subtype.val h))
  let e : ℕ ≃ ℕ := σ.extendDomain (Equiv.refl {n : ℕ // n.Prime})
  have hprime : ∀ k : ℕ, (e k).Prime ↔ k.Prime := by
    intro k
    by_cases hk : k.Prime
    · have heq : e k = (σ ⟨k, hk⟩).val := σ.extendDomain_apply_subtype (Equiv.refl _) hk
      exact iff_of_true (heq ▸ (σ ⟨k, hk⟩).property) hk
    · have heq : e k = k := σ.extendDomain_apply_not_subtype (Equiv.refl _) hk
      rw [heq]
  have hlabel (i : ι) : e (p i) = q i := by
    have heq : e (p i) = (σ (p' i)).val := σ.extendDomain_apply_subtype (Equiv.refl _) (hp i)
    exact heq.trans (congrArg Subtype.val (hσ i))
  have heq : relabel e (∏ i, p i ^ v i) = ∏ i, q i ^ v i := by
    rw [relabel_prime_product e hprime p hp]
    simp [hlabel]
  have hne : (∏ i, p i ^ v i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero
  rw [← heq]
  exact factor_count_relabel e hprime hne

/-- The exceptional small exponent shape cannot give a value strictly between
the weak record 4032 and the next strict record 4320. -/
theorem no_exceptional_shape (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) :
    ¬ (4032 < p ^ 6 * q ^ 2 * r ∧ p ^ 6 * q ^ 2 * r < 4320) := by
  rintro ⟨hlo, hhi⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hp' : p = 2 := by
    by_contra hne
    have hp3 : 3 ≤ p := by omega
    have hbound : (3 : ℕ)^6 * 2^2 * 2 ≤ p^6 * q^2 * r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp3 _)
        (Nat.pow_le_pow_left hq2 _)) hr2
    norm_num at hbound
    omega
  have hq3 : 3 ≤ q := by omega
  rw [hp', mul_assoc] at hlo hhi
  norm_num at hlo hhi
  have hqProd : 64 ≤ q^2 * r ∧ q^2 * r ≤ 67 := by omega
  have hq5 : q ≤ 5 := by
    by_contra h
    have hq6 : 6 ≤ q := by omega
    have hbound : (6 : ℕ)^2 * 2 ≤ q^2 * r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq6 _) hr2
    norm_num at hbound
    omega
  have hq' : q = 3 ∨ q = 5 := by
    have hn : q ≠ 4 := fun h => (by decide : ¬ (4 : ℕ).Prime) (h ▸ hq)
    omega
  rcases hq' with rfl | rfl <;> norm_num at hqProd <;> omega

/-- Removing `r` copies of a factor, and adding them back, are inverse maps. -/
def repeatedFactorEquiv {n d r : ℕ} (hd : 1 < d) (hdiv : d ^ r ∣ n) :
    {s : Factors n // r ≤ s.val.count d} ≃ Factors (n / d ^ r) where
  toFun s := ⟨s.val.val - Multiset.replicate r d, by
    constructor
    · intro x hx
      exact s.val.property.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · have hle := Multiset.le_count_iff_replicate_le.mp s.property
      have hp := congrArg Multiset.prod (Multiset.sub_add_cancel hle)
      rw [Multiset.prod_add, Multiset.prod_replicate, s.val.property.2] at hp
      calc
        (s.val.val - Multiset.replicate r d).prod =
            ((s.val.val - Multiset.replicate r d).prod * d ^ r) / d ^ r :=
          (Nat.mul_div_cancel _ (pow_pos (by omega : 0 < d) _)).symm
        _ = n / d ^ r := congrArg (· / d ^ r) hp⟩
  invFun s := ⟨⟨s.val + Multiset.replicate r d, by
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact s.property.1 x hx
      · simpa [Multiset.eq_of_mem_replicate hx] using hd
    · rw [Multiset.prod_add, s.property.2, Multiset.prod_replicate, Nat.div_mul_cancel hdiv]⟩, by
      simp⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp s.property)
  right_inv s := by
    apply Subtype.ext
    exact Multiset.add_sub_cancel_right

def weight (n : ℕ) : ℕ := n.primeFactorsList.length

private theorem weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight (a * b) = weight a + weight b := by
  simpa [weight] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

/-- The sum of the multiplicative weights of the factors equals the weight of the product. -/
theorem factor_weight_eq (n : ℕ) (s : Factors n) : (s.val.map weight).sum = weight n := by
  obtain ⟨s, hsmall, rfl⟩ := s
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons x s ih =>
    have hx := hsmall x (Multiset.mem_cons_self _ _)
    have hs : ∀ d ∈ s, 1 < d := fun d hd => hsmall d (Multiset.mem_cons_of_mem hd)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, ih hs]
    exact (weight_mul (by omega) (factors_prod_ne_zero s hs)).symm

private theorem card_le_prod (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 < d) :
    s.card + 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd := hs d (Multiset.mem_cons_self _ _)
    have htail := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    rw [Multiset.card_cons, Multiset.prod_cons]
    exact (show s.card + 1 + 1 ≤ 2 * (s.card + 1) by omega).trans
      (Nat.mul_le_mul hd htail)

private theorem member_le_product (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 < d)
    {d : ℕ} (hd : d ∈ s) : d ≤ s.prod := by
  have hle : ({d} : Multiset ℕ) ≤ s := by simpa using Multiset.singleton_le.mpr hd
  have hdvd := Multiset.prod_dvd_prod_of_le hle
  rw [Multiset.prod_singleton] at hdvd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (factors_prod_ne_zero s hs)) hdvd

/-- The actual multiset fiber is finite, so `Nat.card` counts its elements. -/
instance factorsFinite (n : ℕ) : Finite (Factors n) := by
  let code (s : Factors n) (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨s.val.count i.val, by
      have hc := Multiset.count_le_card i.val s.val
      have hp := card_le_prod s.val s.property.1
      rw [s.property.2] at hp
      omega⟩
  apply Finite.of_injective code
  intro s t he
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro d
  by_cases h : d < n + 1
  · exact congrArg (fun f : Fin (n + 1) → Fin (n + 1) => (f ⟨d, h⟩).val) he
  · have hs : d ∉ s.val := by
      intro hd
      have H := member_le_product s.val s.property.1 hd
      rw [s.property.2] at H
      omega
    have ht : d ∉ t.val := by
      intro hd
      have H := member_le_product t.val t.property.1 hd
      rw [t.property.2] at H
      omega
    rw [Multiset.count_eq_zero_of_notMem hs, Multiset.count_eq_zero_of_notMem ht]

/-- Weight the factors of each decomposition by their total prime multiplicity.
Then group by a factor and the number of copies to delete. -/
theorem weighted_recurrence (n : ℕ) :
    weight n * Nat.card (Factors n) =
      ∑ d ∈ Finset.Icc 2 n, ∑ r ∈ Finset.Icc 1 n,
        if d ^ r ∣ n then weight d * Nat.card (Factors (n / d ^ r)) else 0 := by
  classical
  let : Fintype (Factors n) := Fintype.ofFinite _
  have hlocal (s : Factors n) (d : ℕ) :
      ∑ r ∈ Finset.Icc 1 n, (if r ≤ s.val.count d then weight d else 0) =
        weight d * s.val.count d := by
    have hcount : s.val.count d ≤ n := by
      have hs := card_le_prod s.val s.property.1
      rw [s.property.2] at hs
      exact (Multiset.count_le_card _ _).trans (by omega)
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Icc 1 n).filter (· ≤ s.val.count d) =
        Finset.Icc 1 (s.val.count d) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilter]
    simp [Nat.card_Icc, Nat.mul_comm]
  have hglobal (d r : ℕ) (hd : 1 < d) :
      ∑ s : Factors n, (if r ≤ s.val.count d then weight d else 0) =
        if d ^ r ∣ n then weight d * Nat.card (Factors (n / d ^ r)) else 0 := by
    by_cases h : d ^ r ∣ n
    · rw [if_pos h, ← Finset.sum_filter]
      let : Fintype {s : Factors n // r ≤ s.val.count d} := Fintype.ofFinite _
      have ht := Nat.card_congr (repeatedFactorEquiv hd h)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at ht
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ht, Nat.mul_comm]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]
      intro hs
      have hp := Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp hs)
      exact h (by simpa only [Multiset.prod_replicate, s.property.2] using hp)
  have hweight (s : Factors n) :
      weight n = ∑ d ∈ Finset.Icc 2 n, weight d * s.val.count d := by
    rw [← factor_weight_eq n s]
    rw [Finset.sum_multiset_map_count]
    calc
      _ = ∑ d ∈ s.val.toFinset, weight d * s.val.count d :=
        Finset.sum_congr rfl fun d _ => by simp [Nat.mul_comm]
      _ = _ := by
        -- Summands outside the support of this factorization vanish.
        apply Finset.sum_subset
        · intro d hd
          have hmem := Multiset.mem_toFinset.mp hd
          exact Finset.mem_Icc.mpr
            ⟨s.property.1 d hmem, (member_le_product s.val s.property.1 hmem).trans_eq s.property.2⟩
        · intro d _ hnot
          rw [Multiset.count_eq_zero_of_notMem (fun hd => hnot (Multiset.mem_toFinset.mpr hd))]
          simp
  calc
    weight n * Nat.card (Factors n) = ∑ s : Factors n, weight n := by
      rw [Nat.card_eq_fintype_card]
      simp [Nat.mul_comm]
    _ = ∑ s : Factors n, ∑ d ∈ Finset.Icc 2 n, weight d * s.val.count d :=
      Finset.sum_congr rfl fun s _ => hweight s
    _ = ∑ d ∈ Finset.Icc 2 n, ∑ s : Factors n, weight d * s.val.count d :=
      Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 2 n, ∑ s : Factors n,
          ∑ r ∈ Finset.Icc 1 n, (if r ≤ s.val.count d then weight d else 0) :=
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun s _ => (hlocal s d).symm
    _ = ∑ d ∈ Finset.Icc 2 n, ∑ r ∈ Finset.Icc 1 n,
          ∑ s : Factors n, (if r ≤ s.val.count d then weight d else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d h =>
      Finset.sum_congr rfl fun r _ => hglobal d r (Finset.mem_Icc.mp h).1


end A402837

namespace A402837

open Finset

variable {ι : Type*} [Fintype ι]

def primeProduct (p e : ι → ℕ) : ℕ := ∏ i, p i ^ e i

private theorem primeProduct_ne_zero (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    primeProduct p e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i).ne_zero)

private theorem factorization_primeProduct (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) (q : ℕ) :
    (primeProduct p e).factorization q = ∑ i, if p i = q then e i else 0 := by
  classical
  unfold primeProduct
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
  simp [hp, Finsupp.single_apply]

private theorem factorization_primeProduct_at (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (i : ι) :
    (primeProduct p e).factorization (p i) = e i := by
  classical
  rw [factorization_primeProduct p e hp]
  simp [hinj.eq_iff]

private theorem factorization_primeProduct_off (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (q : ℕ) (hq : q ∉ Set.range p) :
    (primeProduct p e).factorization q = 0 := by
  rw [factorization_primeProduct p e hp]
  exact Finset.sum_eq_zero (fun i _ => if_neg fun h => hq ⟨i, h⟩)

private theorem factorization_quotient (p e u : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hu : ∀ i, u i ≤ e i) :
    primeProduct p e / primeProduct p u = primeProduct p (fun i => e i - u i) := by
  have heq : primeProduct p e = primeProduct p (fun i => e i - u i) * primeProduct p u := by
    unfold primeProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hu i)])
  rw [heq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (primeProduct_ne_zero p u hp))]

private theorem primeProduct_pow (p e : ι → ℕ) (r : ℕ) :
    (primeProduct p e) ^ r = primeProduct p (fun i => e i * r) := by
  simp [primeProduct, Finset.prod_pow, pow_mul]

private theorem primeProduct_dvd (p e u : ι → ℕ) (hu : ∀ i, u i ≤ e i) :
    primeProduct p u ∣ primeProduct p e := by
  refine ⟨primeProduct p (fun i => e i - u i), ?_⟩
  unfold primeProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [← pow_add, Nat.add_sub_cancel' (hu i)])

/-- Possible ways to delete a positive number of copies of a factor greater than one. -/
def IntegerCut (n : ℕ) :=
  {dr : ℕ × ℕ // 1 < dr.1 ∧ 0 < dr.2 ∧ dr.1 ^ dr.2 ∣ n}

/-- The same operations indexed by the nonzero exponent vector that is deleted. -/
def ExponentCut (e : ι → ℕ) :=
  {ur : (ι → ℕ) × ℕ //
    (∃ i, 0 < ur.1 i) ∧ 0 < ur.2 ∧ (∀ i, ur.1 i ≤ e i) ∧ ∀ i, ur.2 ∣ ur.1 i}

private def toExponentCut (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (s : IntegerCut (primeProduct p e)) : ExponentCut e := by
  let d := s.val.1
  let r := s.val.2
  let u (i : ι) := (d ^ r).factorization (p i)
  have hd0 : d ≠ 0 := by have := s.property.1; dsimp [d]; omega
  have hr : 0 < r := s.property.2.1
  have hu (i : ι) : u i ≤ e i := by
    have H := (Nat.factorization_le_iff_dvd (pow_ne_zero r hd0)
      (primeProduct_ne_zero p e hp)).mpr s.property.2.2 (p i)
    simpa [u, factorization_primeProduct_at p e hp hpinj i] using H
  refine ⟨⟨u, r⟩, ?_, hr, hu, fun i => ?_⟩
  · by_contra! hz
    have hzero : (d ^ r).factorization = 0 := by
      ext q
      by_cases he : q ∈ Set.range p
      · obtain ⟨i, rfl⟩ := he
        simpa [u] using Nat.eq_zero_of_le_zero (hz i)
      · have hcmp := (Nat.factorization_le_iff_dvd (pow_ne_zero r hd0)
          (primeProduct_ne_zero p e hp)).mpr s.property.2.2 q
        simpa [factorization_primeProduct_off p e hp q he] using hcmp
    have hnot := (Nat.factorization_eq_zero_iff' (d ^ r)).mp hzero
    exact hnot.elim (pow_ne_zero r hd0) (ne_of_gt (one_lt_pow₀ s.property.1 (by omega)))
  · exact ⟨d.factorization (p i), by simp [u, Nat.factorization_pow, Finsupp.smul_apply]⟩

private def fromExponentCut (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (s : ExponentCut e) : IntegerCut (primeProduct p e) := by
  let u := s.val.1
  let r := s.val.2
  let d := primeProduct p (fun i => u i / r)
  have hr : 0 < r := s.property.2.1
  refine ⟨⟨d, r⟩, ?_, hr, ?_⟩
  · obtain ⟨i, hi⟩ := s.property.1
    have hpos : 0 < u i / r := Nat.div_pos (Nat.le_of_dvd hi (s.property.2.2.2 i)) hr
    have hzero : d ≠ 0 := primeProduct_ne_zero p _ hp
    have hone : d ≠ 1 := by
      intro he
      have hpv := factorization_primeProduct_at p (fun i => u i / r) hp hpinj i
      change d.factorization (p i) = u i / r at hpv
      rw [he, Nat.factorization_one] at hpv
      simp at hpv
      omega
    omega
  · change d ^ r ∣ primeProduct p e
    unfold d
    rw [primeProduct_pow]
    exact primeProduct_dvd p e _ (fun i => by
      rw [Nat.div_mul_cancel (s.property.2.2.2 i)]
      exact s.property.2.2.1 i)

/-- Relabeling the repeated-factor sum by the total deleted subvector is bijective. -/
def deletionReindex (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) :
    IntegerCut (primeProduct p e) ≃ ExponentCut e where
  toFun := toExponentCut p e hp hpinj
  invFun := fromExponentCut p e hp hpinj
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · change primeProduct p (fun i =>
        (s.val.1 ^ s.val.2).factorization (p i) / s.val.2) = s.val.1
      have hr := s.property.2.1
      have hd : s.val.1 ≠ 0 := by have := s.property.1; omega
      have hdiv : s.val.1 ∣ primeProduct p e :=
        (dvd_pow_self _ (by omega : s.val.2 ≠ 0)).trans s.property.2.2
      have heq : (primeProduct p (fun i =>
          (s.val.1 ^ s.val.2).factorization (p i) / s.val.2)).factorization =
          s.val.1.factorization := by
        ext q
        by_cases hq : q ∈ Set.range p
        · obtain ⟨i, rfl⟩ := hq
          rw [factorization_primeProduct_at p _ hp hpinj i]
          simp [Nat.factorization_pow, Finsupp.smul_apply, Nat.mul_div_cancel_left _ hr]
        · rw [factorization_primeProduct_off p _ hp q hq]
          have hcmp := (Nat.factorization_le_iff_dvd hd
            (primeProduct_ne_zero p e hp)).mpr hdiv q
          have hz : s.val.1.factorization q = 0 := by
            simpa [factorization_primeProduct_off p e hp q hq] using hcmp
          exact hz.symm
      rw [← Nat.prod_factorization_pow_eq_self (primeProduct_ne_zero p _ hp), heq,
        Nat.prod_factorization_pow_eq_self hd]
    · rfl
  right_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change ((primeProduct p (fun i => s.val.1 i / s.val.2)) ^ s.val.2).factorization
        (p i) = s.val.1 i
      rw [primeProduct_pow, factorization_primeProduct_at p _ hp hpinj i,
        Nat.div_mul_cancel (s.property.2.2.2 i)]
    · rfl

theorem quotient_after_deletion (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (s : ExponentCut e) :
    primeProduct p e / ((deletionReindex p e hp hpinj).symm s).val.1 ^ s.val.2 =
      primeProduct p (fun i => e i - s.val.1 i) := by
  change primeProduct p e / (primeProduct p (fun i => s.val.1 i / s.val.2)) ^ s.val.2 = _
  rw [primeProduct_pow]
  simp only [Nat.div_mul_cancel (s.property.2.2.2 _)]
  exact factorization_quotient p e s.val.1 hp s.property.2.2.1

theorem weight_primeProduct (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    (primeProduct p e).primeFactorsList.length = ∑ i, e i := by
  classical
  have aux (s : Finset ι) : (∏ i ∈ s, p i ^ e i).primeFactorsList.length = ∑ i ∈ s, e i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hi0 : p i ^ e i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
      have hs0 : (∏ j ∈ s, p j ^ e j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hp j).ne_zero
      simpa [(hp i).primeFactorsList_pow, ih] using
        (Nat.perm_primeFactorsList_mul hi0 hs0).length_eq
  exact aux _

theorem weight_of_deleted_factor (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (s : ExponentCut e) :
    ((deletionReindex p e hp hpinj).symm s).val.1.primeFactorsList.length =
      (∑ i, s.val.1 i) / s.val.2 := by
  change (primeProduct p (fun i => s.val.1 i / s.val.2)).primeFactorsList.length = _
  rw [weight_primeProduct p _ hp, Nat.sum_div (fun i _ => s.property.2.2.2 i)]

/-- Transport any weighted factor-counting sum to the deleted-exponent indexing. -/
theorem sum_deletion_reindex (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (F : ℕ → ℕ)
    [Fintype (IntegerCut (primeProduct p e))] [Fintype (ExponentCut e)] :
    (∑ t : IntegerCut (primeProduct p e),
      t.val.1.primeFactorsList.length * F (primeProduct p e / t.val.1 ^ t.val.2)) =
      ∑ s : ExponentCut e,
        ((∑ i, s.val.1 i) / s.val.2) * F (primeProduct p (fun i => e i - s.val.1 i)) := by
  symm
  refine Fintype.sum_equiv (deletionReindex p e hp hpinj).symm _ _ ?_
  intro s
  change _ = ((deletionReindex p e hp hpinj).symm s).val.1.primeFactorsList.length *
    F (primeProduct p e / ((deletionReindex p e hp hpinj).symm s).val.1 ^ s.val.2)
  rw [weight_of_deleted_factor p e hp hpinj s, quotient_after_deletion p e hp hpinj s]

private theorem cut_bounds {n d r : ℕ} (hn : 0 < n)
    (hd : 1 < d) (hr : 0 < r) (h : d ^ r ∣ n) : d ≤ n ∧ r ≤ n := by
  have hb := Nat.le_of_dvd hn h
  have hl : d ≤ d ^ r := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < d) (by omega : 1 ≤ r)
  exact ⟨hl.trans hb, (Nat.lt_pow_self hd).le.trans hb⟩

theorem integerCutFinite {n : ℕ} (hn : 0 < n) : Finite (IntegerCut n) := by
  let code (s : IntegerCut n) : Fin (n + 1) × Fin (n + 1) :=
    let h := cut_bounds hn s.property.1 s.property.2.1 s.property.2.2
    (⟨s.val.1, Nat.lt_succ_of_le h.1⟩, ⟨s.val.2, Nat.lt_succ_of_le h.2⟩)
  apply Finite.of_injective code
  intro s t h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun v : Fin (n + 1) × Fin (n + 1) => v.1.val) h)
    (congrArg (fun v : Fin (n + 1) × Fin (n + 1) => v.2.val) h)

theorem exponentCutFinite (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) : Finite (ExponentCut e) := by
  have hn : 0 < primeProduct p e := Nat.pos_of_ne_zero (primeProduct_ne_zero p e hp)
  let : Finite (IntegerCut (primeProduct p e)) := integerCutFinite hn
  exact Finite.of_equiv _ (deletionReindex p e hp hpinj)

theorem sum_integerCut {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℕ) [Fintype (IntegerCut n)] :
    (∑ s : IntegerCut n, f s.val.1 s.val.2) =
      ∑ d ∈ Finset.Icc 2 n, ∑ r ∈ Finset.Icc 1 n, if d ^ r ∣ n then f d r else 0 := by
  let box := (Finset.Icc 2 n).product (Finset.Icc 1 n)
  have hmem (x : ℕ × ℕ) :
      x ∈ box.filter (fun x => x.1 ^ x.2 ∣ n) ↔
        1 < x.1 ∧ 0 < x.2 ∧ x.1 ^ x.2 ∣ n := by
    obtain ⟨d, r⟩ := x
    constructor
    · intro h
      obtain ⟨hbox, hdiv⟩ := Finset.mem_filter.mp h
      have hpair := Finset.mem_product.mp
        (show (d, r) ∈ (Finset.Icc 2 n).product (Finset.Icc 1 n) from hbox)
      exact ⟨(Finset.mem_Icc.mp hpair.1).1, (Finset.mem_Icc.mp hpair.2).1, hdiv⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨hd, hr⟩ := cut_bounds hn h1 h2 h3
      apply Finset.mem_filter.mpr
      refine ⟨?_, h3⟩
      show (d,r) ∈ (Finset.Icc 2 n).product (Finset.Icc 1 n)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hd⟩, Finset.mem_Icc.mpr ⟨h2, hr⟩⟩
  rw [← Finset.sum_product', ← Finset.sum_filter]
  exact (Finset.sum_subtype (box.filter (fun x => x.1 ^ x.2 ∣ n)) hmem
    (fun x => f x.1 x.2)).symm

theorem reindex_bounded_double_sum (p e : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hpinj : Function.Injective p) (F : ℕ → ℕ) [Fintype (ExponentCut e)] :
    (∑ d ∈ Finset.Icc 2 (primeProduct p e), ∑ r ∈ Finset.Icc 1 (primeProduct p e),
      if d ^ r ∣ primeProduct p e then
        d.primeFactorsList.length * F (primeProduct p e / d ^ r) else 0) =
      ∑ s : ExponentCut e,
        ((∑ i, s.val.1 i) / s.val.2) * F (primeProduct p (fun i => e i - s.val.1 i)) := by
  have hn : 0 < primeProduct p e := Nat.pos_of_ne_zero (primeProduct_ne_zero p e hp)
  let : Finite (IntegerCut (primeProduct p e)) := integerCutFinite hn
  let : Fintype (IntegerCut (primeProduct p e)) := Fintype.ofFinite _
  exact (sum_integerCut hn fun d r => d.primeFactorsList.length * F (primeProduct p e / d ^ r)).symm.trans
    (sum_deletion_reindex p e hp hpinj F)


end A402837
namespace A402837

theorem recurrence_on_exponents {ι : Type*} [Fintype ι]
    (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p)
    [Fintype (ExponentCut e)] :
    (∑ i, e i) * Nat.card (Factors (primeProduct p e)) =
      ∑ s : ExponentCut e,
        ((∑ i, s.val.1 i) / s.val.2) *
          Nat.card (Factors (primeProduct p (fun i => e i - s.val.1 i))) := by
  rw [← weight_primeProduct p e hp]
  exact (weighted_recurrence (primeProduct p e)).trans
    (reindex_bounded_double_sum p e hp hpinj (fun n => Nat.card (Factors n)))

#print axioms factor_count_same_exponents
#print axioms no_exceptional_shape
#print axioms recurrence_on_exponents

end A402837
