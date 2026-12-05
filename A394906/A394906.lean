import A394906PrimeGap
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace A394906

noncomputable section

open scoped BigOperators

/-- The rightmost digit is at index zero. -/
abbrev Word := Nat →₀ Nat

def primePlace (i : Nat) : Nat := Nat.nth Nat.Prime i

private theorem place_prime (i : Nat) : (primePlace i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem place_strict : StrictMono primePlace :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem place_index {p : Nat} (hp : p.Prime) : ∃ i, primePlace i = p := by
  have h := Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime
  exact Set.mem_range.mp (h.symm ▸ hp)

private theorem place_lower (i : Nat) : i + 2 ≤ primePlace i := by
  induction i with
  | zero => simp [primePlace]
  | succ i hi =>
    have h : primePlace i < primePlace (i + 1) := place_strict (by omega)
    omega

def linearValue (w : Nat → Nat) (d : Word) : Nat := d.sum (fun i c => c * w i)

def primeValue (d : Word) : Nat := linearValue primePlace d

def decimalValue (d : Word) : Nat := linearValue (fun i => 10 ^ i) d

def Represents (n : Nat) (d : Word) : Prop :=
  (∀ i, d i < 10) ∧ primeValue d = n

def Optimal (n : Nat) (d : Word) : Prop :=
  Represents n d ∧ ∀ e, Represents n e → decimalValue e ≤ decimalValue d

def cap (i : Nat) : Nat := if i < 2 then 2 else 1

def BoundedDigits (d : Word) : Prop := ∀ i, d i ≤ cap i

private theorem cap_bounds (i : Nat) : 1 ≤ cap i ∧ cap i ≤ 2 := by
  simp [cap]; split <;> decide

private theorem linear_add (w : Nat → Nat) (d e : Word) :
    linearValue w (d + e) = linearValue w d + linearValue w e := by
  unfold linearValue
  exact Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul _ _ _)

private theorem linear_single (w : Nat → Nat) (i k : Nat) :
    linearValue w (Finsupp.single i k) = k * w i := by
  unfold linearValue
  exact Finsupp.sum_single_index (Nat.zero_mul _)

private theorem eval_term_le (w : Nat → Nat) (d : Word) (i : Nat) :
    d i * w i ≤ linearValue w d := by
  by_cases h : i ∈ d.support
  · unfold linearValue Finsupp.sum
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j * w j)) h
  · have hzero := Finsupp.notMem_support_iff.mp h
    simp [hzero]

private theorem place_le_of_nonzero {d : Word} {i : Nat} (h : d i ≠ 0) :
    primePlace i ≤ primeValue d := by
  calc
    _ = 1 * primePlace i := (Nat.one_mul _).symm
    _ ≤ d i * primePlace i := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr h)
    _ ≤ _ := eval_term_le _ _ _

private theorem score_ge_of_nonzero {d : Word} {i : Nat} (h : d i ≠ 0) :
    10 ^ i ≤ decimalValue d := by
  calc
    _ = 1 * 10 ^ i := (Nat.one_mul _).symm
    _ ≤ d i * 10 ^ i := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr h)
    _ ≤ _ := eval_term_le _ _ _

private theorem nine_geom (i : Nat) : (∑ j ∈ Finset.range i, 9 * 10 ^ j) + 1 = 10 ^ i := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

private theorem score_lt_of_support {d : Word} {i : Nat}
    (hzero : ∀ j, i ≤ j → d j = 0) (hvalid : ∀ j, d j < 10) : decimalValue d < 10 ^ i := by
  have hsub : d.support ⊆ Finset.range i := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (hzero j (by omega))
  have hsum : decimalValue d = ∑ j ∈ Finset.range i, d j * 10 ^ j := by
    unfold decimalValue linearValue
    exact Finsupp.sum_of_support_subset d hsub _ (fun _ _ => by simp)
  have hle : decimalValue d ≤ ∑ j ∈ Finset.range i, 9 * 10 ^ j := by
    rw [hsum]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by have := hvalid j; omega)
  have h := nine_geom i
  omega

private theorem bounded_single {i k : Nat} (hk : k ≤ cap i) :
    BoundedDigits (Finsupp.single i k) := by
  intro j
  by_cases h : i = j
  · subst j; simpa using hk
  · simp [h]

private theorem bounded_add_disjoint {d e : Word} (hd : BoundedDigits d) (he : BoundedDigits e)
    (disj : ∀ i, d i = 0 ∨ e i = 0) : BoundedDigits (d + e) := by
  intro i
  rcases disj i with ht | ht
  · simpa only [Finsupp.add_apply, ht, zero_add] using he i
  · simpa only [Finsupp.add_apply, ht, add_zero] using hd i

private theorem bounded_pair {i j : Nat} (hne : i ≠ j) :
    BoundedDigits (Finsupp.single i 1 + Finsupp.single j 1) := by
  apply bounded_add_disjoint (bounded_single (cap_bounds i).1) (bounded_single (cap_bounds j).1)
  intro k
  by_cases hk : i = k
  · subst k; exact Or.inr (by simp [Ne.symm hne])
  · exact Or.inl (by simp [hk])

private theorem bounded_representation (n : Nat) (hn : n ≠ 1) :
    ∃ d : Word, BoundedDigits d ∧ primeValue d = n ∧
      (6 ≤ n → ∃ i, 0 < i ∧ d i ≠ 0) ∧
      (9 ≤ n → ∃ i, 1 < i ∧ d i ≠ 0) ∧
      (10 ≤ n → ∃ i, n / 2 < primePlace i ∧ d i ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 10
    · interval_cases n
      · exact ⟨0, fun i => by simp, by simp [primeValue, linearValue],
          by omega, by omega, by omega⟩
      · exact (hn rfl).elim
      · exact ⟨Finsupp.single 0 1, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace], by omega, by omega, by omega⟩
      · exact ⟨Finsupp.single 1 1, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace], by omega, by omega, by omega⟩
      · exact ⟨Finsupp.single 0 2, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace], by omega, by omega, by omega⟩
      · exact ⟨Finsupp.single 2 1, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace], by omega, by omega, by omega⟩
      · exact ⟨Finsupp.single 1 2, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace],
          fun _ => ⟨1, by decide, by simp⟩, by omega, by omega⟩
      · exact ⟨Finsupp.single 3 1, bounded_single (by decide),
          by simp [primeValue, linear_single, primePlace],
          fun _ => ⟨3, by decide, by simp⟩, by omega, by omega⟩
      · exact ⟨Finsupp.single 2 1 + Finsupp.single 1 1, bounded_pair (by decide),
          by simp [primeValue, linear_add, linear_single, primePlace],
          fun _ => ⟨2, by decide, by simp⟩, by omega, by omega⟩
      · exact ⟨Finsupp.single 3 1 + Finsupp.single 0 1, bounded_pair (by decide),
          by simp [primeValue, linear_add, linear_single, primePlace],
          fun _ => ⟨3, by decide, by simp⟩,
          fun _ => ⟨3, by decide, by simp⟩, by omega⟩
    · obtain ⟨q, hq, hqlo, hqhi⟩ := shortened_bertrand (n / 2) (by omega)
      obtain ⟨j, hj⟩ := place_index hq
      have hsub : n - q < q := by omega
      obtain ⟨e, he, hv, _⟩ := ih (n-q) (by omega) (by omega)
      have he0 : e j = 0 := by
        by_contra hh
        have hcoord : primePlace j ≤ primeValue e := place_le_of_nonzero hh
        rw [hj, hv] at hcoord
        exact (Nat.not_le_of_gt hsub) hcoord
      let d : Word := Finsupp.single j 1 + e
      have hg : BoundedDigits d := by
        apply bounded_add_disjoint (bounded_single (cap_bounds j).1) he
        intro k
        by_cases hk : j = k
        · subst k; exact Or.inr he0
        · exact Or.inl (by simp [hk])
      have hval : primeValue d = n := by
        simp only [d, primeValue, linear_add, linear_single, Nat.one_mul, hj]
        change q + primeValue e = n
        rw [hv]
        exact Nat.add_sub_of_le (by omega)
      have hnonzero : d j ≠ 0 := by simp [d, he0]
      have hbig : 1 < j := by
        by_contra h
        have hp : primePlace j ≤ primePlace 1 := place_strict.monotone (by omega)
        rw [hj, show primePlace 1 = 3 from Nat.nth_prime_one_eq_three] at hp
        omega
      exact ⟨d, hg, hval, fun _ => ⟨j, by omega, hnonzero⟩,
        fun _ => ⟨j, hbig, hnonzero⟩, fun _ => ⟨j, hj.symm ▸ hqlo, hnonzero⟩⟩

/-- Every `n ≥ 2` has a representation that maximizes its ordinary decimal value. -/
theorem optimal_exists (n : Nat) (hn : 2 ≤ n) : ∃ d, Optimal n d := by
  classical
  have hscore (d : Word) (hd : Represents n d) : decimalValue d ≤ 10 ^ n := by
    apply Nat.le_of_lt (score_lt_of_support ?_ hd.1)
    intro i hi
    by_contra h
    have hh := place_le_of_nonzero h
    have hplace := place_lower i
    rw [hd.2] at hh
    omega
  obtain ⟨d, hg, hd, _⟩ := bounded_representation n (by omega)
  have hv : Represents n d := ⟨fun j => lt_of_le_of_lt (hg j)
    (lt_of_le_of_lt (cap_bounds j).2 (by decide)), hd⟩
  let P (c : Nat) := ∃ e, Represents n e ∧ decimalValue e = c
  obtain ⟨e, he, hc⟩ := Nat.findGreatest_spec (P := P) (hscore d hv) ⟨d, hv, rfl⟩
  refine ⟨e, he, ?_⟩
  intro f hf
  rw [hc]
  exact Nat.le_findGreatest (P := P) (hscore f hf) ⟨f, hf, rfl⟩

/-- Dewan's digit bound for the representation with greatest decimal value. -/
theorem optimal_digit_bound {n : Nat} {d : Word} (h : Optimal n d) : BoundedDigits d := by
  classical
  intro k
  by_contra hk
  let bad := d.support.filter (fun i => ¬ d i ≤ cap i)
  have hnonempty : bad.Nonempty := ⟨k, Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (fun w => hk (w.symm ▸ Nat.zero_le (cap k))), hk⟩⟩
  let i := bad.max' hnonempty
  have hibad : ¬ d i ≤ cap i := by
    have hi : i ∈ bad := Finset.max'_mem bad hnonempty
    exact (Finset.mem_filter.mp hi).2
  let low := d.filter (· ≤ i)
  let high := d.filter (i < ·)
  have hsplit : low + high = d := by
    ext j
    by_cases hj : j ≤ i
    · simp [low, high, hj, show ¬ i < j by omega]
    · simp [low, high, hj, show i < j by omega]
  have hhigh : BoundedDigits high := by
    intro j
    by_cases hj : i < j
    · rw [show high j = d j by simp [high, hj]]
      by_contra hjbad
      have hjpos : d j ≠ 0 := fun z => hjbad (z.symm ▸ Nat.zero_le (cap j))
      have hjmem : j ∈ bad := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hjpos, hjbad⟩
      exact hj.not_ge (Finset.le_max' _ _ hjmem)
    · simp [high, hj]
  let m := primeValue low
  have hbudget : d i * primePlace i ≤ m := by
    have ht := eval_term_le primePlace low i
    simpa [m, primeValue, low, Finsupp.filter_apply] using ht
  have hpositive : 2 ≤ m := by
    have hp := place_lower i
    have hw := Nat.mul_le_mul (show 1 ≤ d i by omega) hp
    omega
  obtain ⟨e, he, hval, he6, he9, he10⟩ := bounded_representation m (by omega)
  have hlarge : ∃ j, i < j ∧ e j ≠ 0 := by
    by_cases hi0 : i = 0
    · rw [hi0] at hibad hbudget ⊢
      simp [cap, primePlace] at hibad hbudget
      exact he6 (by omega)
    · by_cases hi1 : i = 1
      · rw [hi1] at hibad hbudget ⊢
        simp [cap, primePlace] at hibad hbudget
        exact he9 (by omega)
      · have hi : 2 ≤ i := by omega
        have hp : 5 ≤ primePlace i := by simpa [primePlace] using place_strict.monotone hi
        have hdigit : 2 ≤ d i := by simp [cap, show ¬ i < 2 by omega] at hibad; omega
        have hlim : 2 * primePlace i ≤ m := (Nat.mul_le_mul_right _ hdigit).trans hbudget
        obtain ⟨j, hj, hnonzero⟩ := he10 (by omega)
        refine ⟨j, place_strict.lt_iff_lt.mp ?_, hnonzero⟩
        omega
  obtain ⟨j, hij, hj⟩ := hlarge
  have hloScore : decimalValue low < 10 ^ (i + 1) := by
    apply score_lt_of_support
    · intro q hq
      simp [low, show ¬ q ≤ i by omega]
    · intro q
      by_cases hq : q ≤ i
      · simpa [low, Finsupp.filter_apply, hq] using h.1.1 q
      · simp [low, hq]
  have hnewScore : 10 ^ (i + 1) ≤ decimalValue e :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hij)).trans (score_ge_of_nonzero hj)
  have hnew : Represents n (high + e) := by
    refine ⟨?_, ?_⟩
    · intro q
      have hq₁ := (hhigh q).trans (cap_bounds q).2
      have hq₂ := (he q).trans (cap_bounds q).2
      simp only [Finsupp.add_apply]
      omega
    · have hold := h.1.2
      rw [← hsplit] at hold
      change linearValue primePlace (low + high) = n at hold
      rw [linear_add] at hold
      change linearValue primePlace (high + e) = n
      rw [linear_add]
      change m + primeValue high = n at hold
      change primeValue high + primeValue e = n
      omega
  have contradiction := h.2 (high + e) hnew
  rw [← hsplit] at contradiction
  change linearValue (fun q => 10 ^ q) (high + e) ≤
    linearValue (fun q => 10 ^ q) (low + high) at contradiction
  rw [linear_add, linear_add] at contradiction
  change decimalValue high + decimalValue e ≤ decimalValue low + decimalValue high at contradiction
  omega

theorem decimal_digit_bound {n : Nat} {d : Word} (h : Optimal n d) :
    d 0 ≤ 2 ∧ d 1 ≤ 2 ∧ ∀ i, 2 ≤ i → d i ≤ 1 := by
  have hd := optimal_digit_bound h
  exact ⟨hd 0, hd 1, fun i hi => by simpa [cap, show ¬i < 2 by omega] using hd i⟩

def decimalDigit (x i : Nat) : Nat := (x / 10 ^ i) % 10

/-- Taking a digit of the ordinary decimal score recovers the given word. -/
theorem digit_of_decimalValue {d : Word} (hvalid : ∀ j, d j < 10) (i : Nat) :
    decimalDigit (decimalValue d) i = d i := by
  let low := d.filter (· < i)
  let high := d.filter (i < ·)
  have hsplit : low + (Finsupp.single i (d i) + high) = d := by
    ext j
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [low, high, hj, hj.ne', hj.not_gt]
    · simp [low, high]
    · simp [low, high, hj, hj.ne, hj.not_gt]
  have hlow : decimalValue low < 10 ^ i := by
    apply score_lt_of_support
    · intro j hj
      simp [low, show ¬ j < i by omega]
    · intro j
      by_cases hj : j < i
      · simpa [low, hj] using hvalid j
      · simp [low, hj]
  have hhigh : 10 ^ (i + 1) ∣ decimalValue high := by
    unfold decimalValue linearValue Finsupp.sum
    apply Finset.dvd_sum
    intro j hj
    have hij : i < j := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hj) (by simp [high, h])
    exact (Nat.pow_dvd_pow _ (Nat.succ_le_of_lt hij)).trans (dvd_mul_left _ _)
  obtain ⟨z, hz⟩ := hhigh
  have hscore : decimalValue d = decimalValue low + 10 ^ i * (d i + 10 * z) := by
    conv_lhs => rw [← hsplit]
    change linearValue (fun j => 10 ^ j) (low + (Finsupp.single i (d i) + high)) = _
    rw [linear_add, linear_add, linear_single]
    change decimalValue low + (d i * 10 ^ i + decimalValue high) = _
    rw [hz, Nat.pow_succ]
    ring
  rw [decimalDigit, hscore, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hvalid i)]

/-- The OEIS value maximizes the ordinary decimal number among prime-place representations. -/
noncomputable def a (n : Nat) : Nat :=
  if hn : 2 ≤ n then decimalValue (Classical.choose (optimal_exists n hn)) else 0

theorem a_digit_bound (n : Nat) (hn : 2 ≤ n) :
    decimalDigit (a n) 0 ≤ 2 ∧ decimalDigit (a n) 1 ≤ 2 ∧
      ∀ i, 2 ≤ i → decimalDigit (a n) i ≤ 1 := by
  have hd : Optimal n (Classical.choose (optimal_exists n hn)) :=
    Classical.choose_spec (optimal_exists n hn)
  simp only [a, dif_pos hn, digit_of_decimalValue hd.1.1]
  exact decimal_digit_bound hd

#print axioms optimal_exists
#print axioms decimal_digit_bound
#print axioms a_digit_bound

end

end A394906
