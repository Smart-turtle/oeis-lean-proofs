import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.IntervalCases

/-! OEIS A342366, https://oeis.org/A342366.

The recursion starts with 1 and 2. Subsequent entries are the least unused
positive integer sharing a nontrivial factor and no decimal digit with the
preceding entry. Several positive integers can never occur under this rule.
-/

namespace A342366

/-- Admissibility at a position, with the original one-based indexing. -/
def Candidate (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ j, 1 ≤ j → j < n → a j ≠ m) ∧ 1 < Nat.gcd m (a (n - 1)) ∧
    ∀ d ∈ Nat.digits 10 m, d ∉ Nat.digits 10 (a (n - 1))

/-- The exact greedy sequence specifications of A342366. -/
def IsSequence (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n, 2 < n → IsLeast {m | Candidate a n m} (a n)

private theorem term_positive {a : ℕ → ℕ} (ha : IsSequence a) {n : ℕ} (hn : 1 ≤ n) :
    0 < a n := by
  by_cases h1 : n = 1
  · simp [h1, ha.1]
  by_cases h2 : n = 2
  · simp [h2, ha.2.1]
  exact (ha.2.2 n (by omega)).1.1

/-- A positive integer containing all nonzero digits shares a digit with every
positive integer, so it cannot appear at a position after the two seeds. -/
theorem avoids_all_nonzero_digits {a : ℕ → ℕ} (ha : IsSequence a)
    {m : ℕ} (hall : ∀ d, 1 ≤ d → d ≤ 9 → d ∈ Nat.digits 10 m)
    {n : ℕ} (hn : 2 < n) : a n ≠ m := by
  intro heq
  let z := a (n - 1)
  have hz : z ≠ 0 := Nat.ne_of_gt (term_positive ha (by omega))
  let hlist : Nat.digits 10 z ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hz
  let d := (Nat.digits 10 z).getLast hlist
  have hd : d ∈ Nat.digits 10 z := List.getLast_mem hlist
  have hdpos : d ≠ 0 := Nat.getLast_digit_ne_zero 10 hz
  have hdbound : d < 10 := Nat.digits_lt_base (by decide) hd
  have hm : Candidate a n (a n) := (ha.2.2 n hn).1
  exact hm.2.2.2 d (heq.symm ▸ hall d (by omega) (by omega)) hd

theorem misses_123456789 {a : ℕ → ℕ} (ha : IsSequence a) (n : ℕ) (hn : 1 ≤ n) :
    a n ≠ 123456789 := by
  by_cases h1 : n = 1
  · simp [h1, ha.1]
  by_cases h2 : n = 2
  · simp [h2, ha.2.1]
  apply avoids_all_nonzero_digits ha _ (by omega)
  intro d hlo hhi
  interval_cases d <;> decide

/-- A342366's range cannot be all positive integers. -/
theorem disproof : ¬ ∃ a : ℕ → ℕ, IsSequence a ∧ ∀ m : ℕ, 0 < m → ∃ n ≥ 1, a n = m := by
  rintro ⟨a, ha, hsurj⟩
  obtain ⟨n, hn, heq⟩ := hsurj 123456789 (by decide)
  exact misses_123456789 ha n hn heq

private def copies (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => x + 10 ^ (Nat.digits 10 x).length * copies x n

private theorem copies_large {x : ℕ} (hx : 0 < x) (B : ℕ) : B < copies x B := by
  induction B with
  | zero => exact hx
  | succ B ih =>
    have hpow : 1 ≤ (10 : ℕ) ^ (Nat.digits 10 x).length := Nat.pow_pos (by decide)
    have hh := Nat.mul_le_mul_right (copies x B) hpow
    simp only [one_mul] at hh
    rw [copies]
    omega

private theorem dvd_copies (x B : ℕ) : x ∣ copies x B := by
  induction B with
  | zero => exact dvd_refl x
  | succ B ih => exact Nat.dvd_add (dvd_refl x) (dvd_mul_of_dvd_right ih _)

private theorem copies_digits {x d : ℕ} (B : ℕ) :
    d ∈ Nat.digits 10 (copies x B) → d ∈ Nat.digits 10 x := by
  induction B with
  | zero => exact id
  | succ B ih =>
    rw [copies, ← Nat.digits_append_digits (by decide : 0 < 10)]
    exact fun h => (List.mem_append.mp h).elim id ih

private def Adjacent (x y : ℕ) : Prop :=
  1 < Nat.gcd y x ∧ ∀ d ∈ Nat.digits 10 y, d ∉ Nat.digits 10 x

private def Admissible (x : ℕ) (seen : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ seen ∧ Adjacent x m

private theorem le_sum_of_mem {m : ℕ} {seen : List ℕ} (h : m ∈ seen) : m ≤ seen.sum := by
  induction seen with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · simp
    · exact Nat.le_trans (ih hh) (Nat.le_add_left _ _)

private theorem existsAdmissible {x y : ℕ} (hy : 0 < y) (hxy : Adjacent y x)
    (seen : List ℕ) : ∃ m, Admissible x seen m := by
  let m := copies y seen.sum
  have hbig := copies_large hy seen.sum
  refine ⟨m, by omega, ?_, ?_, ?_⟩
  · intro hm
    exact (Nat.not_lt_of_ge (le_sum_of_mem hm)) hbig
  · have hdiv : Nat.gcd x y ∣ Nat.gcd m x := Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_right x y) (dvd_copies y seen.sum)) (Nat.gcd_dvd_left x y)
    exact Nat.lt_of_lt_of_le hxy.1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)
  · intro d hd hx
    exact hxy.2 d hx (copies_digits seen.sum hd)

private noncomputable def next (x : ℕ) (seen : List ℕ) : ℕ := by
  classical
  exact if h : ∃ m, Admissible x seen m then Nat.find h else 0

private theorem next_spec {x : ℕ} {seen : List ℕ} (h : ∃ m, Admissible x seen m) :
    Admissible x seen (next x seen) ∧ ∀ m, Admissible x seen m → next x seen ≤ m := by
  classical
  unfold next
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

private structure State where
  prior : ℕ
  current : ℕ
  seen : List ℕ

private noncomputable def state : ℕ → State
  | 0 => ⟨2, 4, [4, 2, 1]⟩
  | k + 1 =>
    let old := state k
    let entry := next old.current old.seen
    ⟨old.current, entry, entry :: old.seen⟩

private theorem state_valid (k : ℕ) :
    0 < (state k).prior ∧ 0 < (state k).current ∧ Adjacent (state k).prior (state k).current := by
  induction k with
  | zero =>
    change 0 < 2 ∧ 0 < 4 ∧ Adjacent 2 4
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro d hd
    have h : Nat.digits 10 4 = [4] := by decide
    rw [h] at hd
    have hd' : d = 4 := List.mem_singleton.mp hd
    subst d
    decide
  | succ k ih =>
    have hs := next_spec (existsAdmissible ih.1 ih.2.2 (state k).seen)
    exact ⟨ih.2.1, hs.1.1, hs.1.2.2⟩

noncomputable def sequence : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => (state k).current

private theorem mem_state (m k : ℕ) :
    m ∈ (state k).seen ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 3 ∧ sequence i = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      change m ∈ [4, 2, 1] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨3, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨i, hi, hs, he⟩
      have cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl <;> simp [← he, sequence, state]
  | succ k ih =>
    change m ∈ sequence (k + 1 + 3) :: (state k).seen ↔ _
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | ht
      · exact ⟨k+1+3, by omega, Nat.le_refl _, he.symm⟩
      · obtain ⟨i, hi, hk, he⟩ := ih.mp ht
        exact ⟨i, hi, by omega, he⟩
    · rintro ⟨i, hi, hk, he⟩
      apply List.mem_cons.mpr
      by_cases h : i = k+1+3
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr (ih.mpr ⟨i, hi, by omega, he⟩)

private theorem third_step : IsLeast {m | Candidate sequence 3 m} (sequence 3) := by
  constructor
  · refine ⟨by decide, ?_, by decide, ?_⟩
    · intro j hj hj' he
      have cases : j = 1 ∨ j = 2 := by omega
      rcases cases with rfl | rfl
      · exact (by decide : (1 : ℕ) ≠ 4) he
      · exact (by decide : (2 : ℕ) ≠ 4) he
    · intro d hd
      change d ∈ Nat.digits 10 4 at hd
      rw [show Nat.digits 10 4 = [4] by decide] at hd
      have h : d = 4 := List.mem_singleton.mp hd
      subst d
      decide
  · intro m hm
    by_contra h
    have hcase : m = 1 ∨ m = 2 ∨ m = 3 := by have := hm.1; change ¬ 4 ≤ m at h; omega
    rcases hcase with rfl | rfl | rfl
    · exact hm.2.1 1 (by decide) (by decide) rfl
    · exact hm.2.1 2 (by decide) (by decide) rfl
    · exact (by decide : ¬ 1 < Nat.gcd 3 2) hm.2.2.1

/-- The OEIS recurrence can always be extended, so its nonoccurrence theorem
applies to a well-defined infinite greedy sequence. -/
theorem exists_sequence : ∃ a : ℕ → ℕ, IsSequence a := by
  refine ⟨sequence, rfl, rfl, ?_⟩
  intro n hn
  by_cases h : n = 3
  · simpa [h] using third_step
  have hform : n = n - 4 + 1 + 3 := by omega
  let k := n - 4
  change n = k + 1 + 3 at hform
  have hpred : n - 1 = k + 3 := by omega
  let s := state k
  have ha := state_valid k
  have hs := next_spec (existsAdmissible ha.1 ha.2.2 s.seen)
  have hterm : sequence n = next s.current s.seen := by rw [hform]; rfl
  have equivalent (m : ℕ) : Candidate sequence n m ↔ Admissible s.current s.seen m := by
    unfold Candidate Admissible Adjacent
    rw [hpred]
    change (0 < m ∧ (∀ j, 1 ≤ j → j < n → sequence j ≠ m) ∧ _ ∧ _) ↔ (0 < m ∧ m ∉ (state k).seen ∧ _ ∧ _)
    constructor
    · rintro ⟨hm, hf, hg, hd⟩
      refine ⟨hm, ?_, hg, hd⟩
      intro ht
      obtain ⟨i, hi, hi', he⟩ := (mem_state m k).mp ht
      exact hf i hi (by omega) he
    · rintro ⟨hm, hf, hg, hd⟩
      refine ⟨hm, ?_, hg, hd⟩
      intro i hi hi' he
      exact hf ((mem_state m k).mpr ⟨i, hi, by omega, he⟩)
  rw [hterm]
  exact ⟨(equivalent _).mpr hs.1, fun m hm => hs.2 m ((equivalent m).mp hm)⟩

end A342366

#print axioms A342366.disproof
#print axioms A342366.exists_sequence
