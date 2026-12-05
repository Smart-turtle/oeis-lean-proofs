import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadratic growth of OEIS A402613

OEIS A402613 (https://oeis.org/A402613) sums row n of A032531, starting with
row zero. A cell in column k records the current count of k and immediately
increments the count for the value just written.

There are T = n(n+1)/2 earlier cells. Let G count those whose output is at
most n. Among column numbers 0 through n, let H consist of those previously
output more than n times. Their combined frequency is at most G, hence
(n+1)|H| is at most G. Any earlier output greater than n must have come
from a column in H, and each such column was read at most n times.
Thus T-G is at most n|H| and at most G. Row n counts all G earlier
occurrences and possibly additional occurrences written within that row.
Consequently 4*a(n) is at least n(n+1). This determines the order of
growth without determining a limiting ratio.
-/

namespace A402613

private def increment (s : ℕ → ℕ) (value : ℕ) (k : ℕ) : ℕ :=
  s k + if k = value then 1 else 0

/-- Process the columns from left to right. Return the counters and the entries written. -/
def run (s : ℕ → ℕ) : List ℕ → (ℕ → ℕ) × List ℕ
  | [] => (s, [])
  | k :: ks =>
    let value := s k
    let rest := run (increment s value) ks
    (rest.1, value :: rest.2)

/-- The input columns for all rows preceding row `n`. -/
def columns : ℕ → List ℕ
  | 0 => []
  | n + 1 => columns n ++ List.range (n + 1)

def zeroCounter : ℕ → ℕ := fun _ => 0

def row (n : ℕ) : List ℕ :=
  (run (run zeroCounter (columns n)).1 (List.range (n + 1))).2

def a (n : ℕ) : ℕ := (row n).sum

private theorem run_append (s : ℕ → ℕ) (xs ys : List ℕ) :
    run s (xs ++ ys) =
      (let left := run s xs
       let right := run left.1 ys
       (right.1, left.2 ++ right.2)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    rw [ih]

private theorem run_length (s : ℕ → ℕ) (xs : List ℕ) :
    (run s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp [run, ih]

private theorem run_count (s : ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    (run s xs).1 k = s k + (run s xs).2.count k := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run, ih, increment, List.count_cons]
    by_cases h : k = s x
    · simp [h, Nat.add_comm, Nat.add_assoc]
    · simp [h, Ne.symm h]

private theorem run_mono (s : ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    s k ≤ (run s xs).1 k := by
  rw [run_count]
  omega

private theorem map_sum_mono (xs : List ℕ) (f g : ℕ → ℕ) (h : ∀ k, f k ≤ g k) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Nat.add_le_add (h x) ih

private theorem input_sum_le (s : ℕ → ℕ) (xs : List ℕ) :
    (xs.map s).sum ≤ (run s xs).2.sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hpoint : ∀ k, s k ≤ increment s (s x) k := fun k => Nat.le_add_right _ _
    have hsum := map_sum_mono xs _ _ hpoint
    simp only [run, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (hsum.trans (ih _)) _

private theorem output_sum_le (s cap : ℕ → ℕ) (xs : List ℕ)
    (hcap : ∀ k, (run s xs).1 k ≤ cap k) :
    (run s xs).2.sum ≤ (xs.map cap).sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hx := (run_mono s (x :: xs) x).trans (hcap x)
    simp only [run, List.map_cons, List.sum_cons]
    exact Nat.add_le_add hx (ih _ hcap)

private theorem output_countP_le (s cap : ℕ → ℕ) (xs : List ℕ) (n : ℕ)
    (hcap : ∀ k, (run s xs).1 k ≤ cap k) :
    (run s xs).2.countP (fun v => decide (n < v)) ≤
      xs.countP (fun k => decide (n < cap k)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hx := (run_mono s (x :: xs) x).trans (hcap x)
    have hrest := ih _ hcap
    simp only [run, List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

private theorem length_columns (n : ℕ) :
    2 * (columns n).length = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [columns, List.length_append, List.length_range]
    nlinarith

private theorem map_sum_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map (fun k => f k + g k)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ih, Nat.add_left_comm, Nat.add_assoc]

private theorem indicator_sum (xs : List ℕ) (v : ℕ) (h : xs.Nodup) :
    (xs.map (fun k => if k = v then 1 else 0)).sum = if v ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have nx := (List.nodup_cons.mp h).1
    have hx := (List.nodup_cons.mp h).2
    by_cases e : x = v
    · subst x
      simp [ih hx, nx]
    · simp [ih hx, e, Ne.symm e]

private theorem sum_counts (xs ys : List ℕ) (h : xs.Nodup) :
    (xs.map (fun k => ys.count k)).sum = ys.countP (fun v => decide (v ∈ xs)) := by
  induction ys with
  | nil =>
    simp
  | cons y ys ih =>
    simp only [List.count_cons, List.countP_cons, decide_eq_true_eq]
    have heq : (fun k => ys.count k + (if y == k then 1 else 0)) =
        (fun k => ys.count k + (if k = y then 1 else 0)) := by
      funext k
      by_cases e : k = y
      · simp [e]
      · simp [e, Ne.symm e]
    rw [heq, map_sum_add, indicator_sum xs y h, ih]

private theorem threshold_count (xs : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (b : ℕ)
    (hp : ∀ k, p k = true → b ≤ f k) :
    b * xs.countP p ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    split
    · rename_i hx
      have hb := hp x hx
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [Nat.add_zero]
      omega

private theorem range_count_mono (p : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (List.range m).countP p ≤ (List.range n).countP p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, List.range_succ, List.countP_append]
    omega

private theorem columns_count_le (p : ℕ → Bool) (m n : ℕ) (h : m ≤ n) :
    (columns m).countP p ≤ m * (List.range n).countP p := by
  induction m with
  | zero => simp [columns]
  | succ m ih =>
    have hprev := ih (by omega)
    have hrow := range_count_mono p h
    simp only [columns, List.countP_append, Nat.succ_mul]
    omega

private theorem count_complements (xs : List ℕ) (n : ℕ) :
    xs.countP (fun v => decide (v < n + 1)) + xs.countP (fun v => decide (n < v)) =
      xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq, List.length_cons]
    split <;> split <;> omega

private theorem total_cap (xs keys : List ℕ) (hk : keys.Nodup) :
    (keys.map (run zeroCounter xs).1).sum ≤ xs.length := by
  simp only [show (run zeroCounter xs).1 = (fun k => (run zeroCounter xs).2.count k) from
    funext fun k => by simp [run_count, zeroCounter]]
  rw [sum_counts keys _ hk, ← run_length zeroCounter xs]
  exact List.countP_le_length

/-- The upper bound given in the OEIS entry, with no division. -/
theorem upper_bound (n : ℕ) : 2 * a n ≤ n * (n + 3) := by
  let state := (run zeroCounter (columns n)).1
  let prior := run state (List.range n)
  have hcap : prior.1 = (run zeroCounter (columns n ++ List.range n)).1 := by
    rw [run_append]
  have hm := output_sum_le state prior.1 (List.range n) (fun k => le_rfl)
  have hs : a n ≤ ((List.range (n + 1)).map prior.1).sum := by
    unfold a row
    rw [List.range_succ, run_append]
    simp only [run, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Nat.add_le_add_right hm _
  have ht := total_cap (columns n ++ List.range n) (List.range (n + 1)) List.nodup_range
  rw [← hcap, List.length_append, List.length_range] at ht
  have hl := length_columns n
  nlinarith

/-- At least half of the preceding outputs contribute to the current row.
Every output above `n` is written in a column whose final counter exceeds `n`.
Such a column occurs at most `n` times, and its counter contributes more than
`n` to the number of preceding outputs at most `n`. -/
theorem lower_bound (n : ℕ) : n * (n + 1) ≤ 4 * a n := by
  let T := (columns n).length
  let result := run zeroCounter (columns n)
  let high : ℕ → Bool := fun k => decide (n < result.1 k)
  let highCount := (List.range (n + 1)).countP high
  let bad := result.2.countP (fun v => decide (n < v))
  let good := result.2.countP (fun v => decide (v < n + 1))
  have hGoodMass : ((List.range (n + 1)).map result.1).sum = good := by
    simp only [show result.1 = (fun k => result.2.count k) from
      funext fun k => by simp [result, run_count, zeroCounter],
      sum_counts _ _ List.nodup_range, List.mem_range, good]
  have hThreshold : (n + 1) * highCount ≤ good := by
    rw [← hGoodMass]
    refine threshold_count _ high result.1 (n + 1) ?_
    intro k hk
    simpa [high, Nat.succ_le_iff] using hk
  have hBadCount : bad ≤ n * highCount := by
    exact (output_countP_le zeroCounter result.1 (columns n) n (fun _ => le_rfl)).trans
      (columns_count_le high n (n + 1) (Nat.le_succ n))
  have hBad : bad ≤ good := by
    exact hBadCount.trans ((Nat.mul_le_mul_right highCount (Nat.le_succ n)).trans hThreshold)
  have hTotal : good + bad = T := by
    dsimp [good, bad, T, result]
    rw [count_complements, run_length]
  have hGood : good ≤ a n := hGoodMass.symm.le.trans (input_sum_le _ _)
  have hT : 2 * T = n * (n + 1) := length_columns n
  omega

theorem quadratic_bounds (n : ℕ) :
    n * (n + 1) ≤ 4 * a n ∧ 2 * a n ≤ n * (n + 3) :=
  ⟨lower_bound n, upper_bound n⟩

example : (List.range 12).map a = [0, 2, 4, 8, 13, 19, 25, 32, 38, 47, 57, 67] := by
  decide

#print axioms quadratic_bounds

end A402613
