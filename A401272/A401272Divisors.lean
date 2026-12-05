import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace A401272

/-- A positive integer is abundant when the sum of its divisors exceeds twice itself. -/
def Abundant (n : ℕ) : Prop := 2*n < ∑ d ∈ n.divisors, d

private def pairValue (n cutoff d : ℕ) := d + (if cutoff < n/d then n/d else 0)

private def sigmaLoop (n cutoff : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sigmaLoop n cutoff k + if n % k = 0 then pairValue n cutoff k else 0

/-- Sum small divisors and their complementary large divisors, counting a square root once. -/
def fastSigma (n : ℕ) : ℕ :=
  if n=0 then 0 else sigmaLoop n n.sqrt (n.sqrt+1)

private theorem loop_eq (n s k : ℕ) :
    sigmaLoop n s k = ∑ d ∈ Finset.range k, if n % d = 0 then pairValue n s d else 0 := by
  induction k with
  | zero => simp [sigmaLoop]
  | succ k ih => rw [sigmaLoop, ih, Finset.sum_range_succ]

theorem fastSigma_eq (n : ℕ) : fastSigma n = ∑ d ∈ n.divisors, d := by
  by_cases h0 : n=0
  · subst n; simp [fastSigma]
  rw [fastSigma, if_neg h0, loop_eq, ← Finset.sum_filter]
  let s := n.sqrt
  let small := n.divisors.filter (fun d => d ≤ s)
  have he : (Finset.range (s+1)).filter (fun d => n%d=0) = small := by
    ext d
    simp only [small, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero, and_comm]
    tauto
  change ∑ d ∈ (Finset.range (s+1)).filter (fun d => n%d=0), pairValue n s d = _
  rw [he]
  let lo (d : ℕ) := if d ≤ s then d else 0
  let hi (d : ℕ) := if s < d then d else 0
  have heq (d) (hd : d ∈ n.divisors) :
      (if d ≤ s then pairValue n s d else 0) = lo d + hi (n/d) := by
    by_cases hl : d ≤ s
    · simp [hl, pairValue, lo, hi]
    · have hb : n/d ≤ s := (Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm).resolve_left hl
      simp [hl, lo,hi, Nat.not_lt.mpr hb]
  change ∑ d ∈ n.divisors.filter (fun d => d ≤ s), pairValue n s d = _
  rw [Finset.sum_filter]
  calc
    _ = ∑ d ∈ n.divisors, (lo d + hi (n/d)) := Finset.sum_congr rfl heq
    _ = _ := by
      rw [Finset.sum_add_distrib, Nat.sum_div_divisors, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d≤s <;> simp [lo,h,Nat.lt_of_not_ge,Nat.not_lt.mpr]

theorem abundant_iff (n : ℕ) : Abundant n ↔ 2*n < fastSigma n := by rw [fastSigma_eq]; rfl

#print axioms fastSigma_eq
end A401272

