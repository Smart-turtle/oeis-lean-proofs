import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace A397524

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private theorem digitStep (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.sum_cons]

theorem digitSum_block (k lo hi : ℕ) (hl : lo < 10^k) :
    digitSum (lo + 10^k * hi) = digitSum lo + digitSum hi := by
  induction k generalizing lo with
  | zero =>
    have h : lo = 0 := by simpa using hl
    simp [h, digitSum]
  | succ k ih =>
    have hpow : 10 ^ (k+1) = 10 * 10^k := pow_succ' _ _
    have hdiv : lo / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hl)
    rw [digitStep (lo + 10^(k+1) * hi), digitStep lo, hpow, Nat.mul_assoc]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih _ hdiv]
    omega

/-- A structurally recursive checker for finite blocks, padded to the supplied width. -/
def boundedSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 10 + boundedSum k (n / 10)

theorem boundedSum_eq (k n : ℕ) (h : n < 10^k) : boundedSum k n = digitSum n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    decide
  | succ k ih =>
    rw [boundedSum, digitStep n, ih]
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)


/-- Arithmetic evaluation of a list of decimal blocks, least significant first. -/
def blocks (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | lo :: rest => lo + base * blocks base rest

theorem digitSum_blocks (k : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 10^k) :
    digitSum (blocks (10^k) xs) = (xs.map digitSum).sum := by
  induction xs with
  | nil => simp [blocks, digitSum]
  | cons a xs ih =>
    rw [blocks, digitSum_block _ _ _ (h _ (by simp)), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- At T = 10^20 this is 5T^4 + 3T^3 - 2T^2 + 6T + 2. -/
def A : ℕ := 500000000000000000002999999999999999999980000000000000000000600000000000000000002

def witness (k : ℕ) := A * (10^k + 1)

set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem sum2 (k : ℕ) (hk : 324 ≤ k) : digitSum ((witness k)^2) = 1270 := by
  let xs : List ℕ := [A^2, 2 * A^2, A^2]
  have small : ∀ x ∈ xs, x < 10^324 := by decide
  have expand : (witness k)^2 = blocks (10^k) xs := by
    simp only [xs, blocks, witness]
    ring
  rw [expand, digitSum_blocks _ _ (fun x hx => lt_of_lt_of_le (small _ hx)
    (Nat.pow_le_pow_right (by decide : 0 < 10) hk))]
  change (List.map digitSum xs).sum = 1270
  have hmap : xs.map digitSum = xs.map (boundedSum 324) := by
    apply List.map_congr_left
    intro n hn
    exact (boundedSum_eq _ _ (small _ hn)).symm
  rw [hmap]
  decide

private theorem sum3 (k : ℕ) (hk : 324 ≤ k) : digitSum ((witness k)^3) = 1270 := by
  let xs : List ℕ := [A^3, 3 * A^3, 3 * A^3, A^3]
  have small : ∀ x ∈ xs, x < 10^324 := by decide
  have expand : (witness k)^3 = blocks (10^k) xs := by
    simp only [xs, blocks, witness]
    ring
  rw [expand, digitSum_blocks _ _ (fun x hx => lt_of_lt_of_le (small _ hx)
    (Nat.pow_le_pow_right (by decide : 0 < 10) hk))]
  change (List.map digitSum xs).sum = 1270
  have hmap : xs.map digitSum = xs.map (boundedSum 324) := by
    apply List.map_congr_left
    intro n hn
    exact (boundedSum_eq _ _ (small _ hn)).symm
  rw [hmap]
  decide

private theorem sum4 (k : ℕ) (hk : 324 ≤ k) : digitSum ((witness k)^4) = 1270 := by
  let xs : List ℕ := [A^4, 4 * A^4, 6 * A^4, 4 * A^4, A^4]
  have small : ∀ x ∈ xs, x < 10^324 := by decide
  have expand : (witness k)^4 = blocks (10^k) xs := by
    simp only [xs, blocks, witness]
    ring
  rw [expand, digitSum_blocks _ _ (fun x hx => lt_of_lt_of_le (small _ hx)
    (Nat.pow_le_pow_right (by decide : 0 < 10) hk))]
  change (List.map digitSum xs).sum = 1270
  have hmap : xs.map digitSum = xs.map (boundedSum 324) := by
    apply List.map_congr_left
    intro n hn
    exact (boundedSum_eq _ _ (small _ hn)).symm
  rw [hmap]
  decide

/-- The whole family has last digit two and the same three decimal digit sums. -/
theorem family (k : ℕ) (hk : 324 ≤ k) :
    witness k % 10 = 2 ∧ digitSum ((witness k)^2) = 1270 ∧
      digitSum ((witness k)^3) = 1270 ∧ digitSum ((witness k)^4) = 1270 := by
  refine ⟨?_, sum2 k hk, sum3 k hk, sum4 k hk⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [witness, pow_succ, Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod,
    zero_add, Nat.one_mod, mul_one, Nat.mod_mod]
  decide

/-- A397524 contains integers beyond every prescribed bound. -/
theorem unbounded (limit : ℕ) :
    ∃ n : ℕ, limit < n ∧ ¬ 10 ∣ n ∧
      digitSum (n^2) = digitSum (n^3) ∧ digitSum (n^3) = digitSum (n^4) := by
  let k := 324 + limit
  obtain ⟨hd, h2, h3, h4⟩ := family k (by dsimp [k]; omega)
  have hpow : limit < 10 ^ k := by
    have step : ∀ j : ℕ, j < 10 ^ j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    exact lt_of_le_of_lt (by dsimp [k]; omega) (step k)
  have hA : 1 ≤ A := by decide
  have hw : 10 ^ k + 1 ≤ witness k := by
    simpa [witness] using Nat.mul_le_mul_right (10 ^ k + 1) hA
  exact ⟨witness k, by omega, fun h => by have := Nat.mod_eq_zero_of_dvd h; omega,
    h2.trans h3.symm, h3.trans h4.symm⟩

#print axioms family
#print axioms unbounded

end A397524
