import Std
import Init.Data.Nat.Sqrt.Lemmas

/-! The maximal decreasing blocks in OEIS A399084. -/

namespace A399084

structure State where
  current : Nat
  seen : List Nat

def start : State := ⟨1, [1, 0]⟩

def step (s : State) : State :=
  let prev := s.current - 1
  let next := if prev ∈ s.seen then s.current + s.current.sqrt else prev
  ⟨next, next :: s.seen⟩

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => step (run n s)

def state (n : Nat) : State := run (n - 1) start

def a (n : Nat) : Nat := if n = 0 then 0 else (state n).current

def Full (s : State) (x : Nat) : Prop :=
  s.current = x ∧ ∀ y, y ∈ s.seen ↔ y ≤ x

def Descending (s : State) (x m j : Nat) : Prop :=
  s.current = x + m - j ∧
    ∀ y, y ∈ s.seen ↔ y ≤ x ∨ (x + m - j ≤ y ∧ y ≤ x + m)

private theorem sqrt_of_bounds {x m : Nat} (lo : m * m ≤ x)
    (hi : x < (m + 1) * (m + 1)) : x.sqrt = m := by
  apply Nat.le_antisymm
  · by_cases h : x.sqrt ≤ m
    · exact h
    · have sq := Nat.mul_self_le_mul_self (show m + 1 ≤ x.sqrt by omega)
      have := Nat.sqrt_le x
      omega
  · by_cases h : m ≤ x.sqrt
    · exact h
    · have sq := Nat.mul_self_le_mul_self (show x.sqrt + 1 ≤ m by omega)
      have := Nat.lt_succ_sqrt x
      simp only [Nat.succ_eq_add_one] at this
      omega

private theorem jump (s : State) (h : s.current - 1 ∈ s.seen) :
    step s = ⟨s.current + s.current.sqrt, (s.current + s.current.sqrt) :: s.seen⟩ := by
  simp [step, h]

private theorem down (s : State) (h : s.current - 1 ∉ s.seen) :
    step s = ⟨s.current - 1, (s.current - 1) :: s.seen⟩ := by
  simp [step, h]

private theorem run_add (n k : Nat) (s : State) : run (n + k) s = run k (run n s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

private theorem state_add {n : Nat} (hn : 0 < n) (k : Nat) :
    state (n + k) = run k (state n) := by
  change run (n + k - 1) start = run k (run (n - 1) start)
  rw [show n + k - 1 = n - 1 + k by omega, run_add]

private theorem descending_from_full {s : State} {x m : Nat} (full : Full s x)
    (hsqrt : x.sqrt = m) (j : Nat) (hj : j < m) : Descending (run (j + 1) s) x m j := by
  induction j with
  | zero =>
    have hm := full.2 (s.current - 1) |>.2 (by rw [full.1]; omega)
    change Descending (step s) x m 0
    rw [jump s hm, full.1, hsqrt]
    constructor
    · simp
    · intro y
      simp only [List.mem_cons, full.2, Nat.sub_zero]
      omega
  | succ j ih =>
    let t := run (j + 1) s
    have previous : Descending t x m j := ih (by omega)
    have fresh : t.current - 1 ∉ t.seen := by
      rw [previous.2, previous.1]
      omega
    change Descending (step t) x m (j + 1)
    rw [down t fresh, previous.1]
    constructor
    · simp only
      omega
    · intro y
      simp only [List.mem_cons, previous.2]
      omega

private theorem full_after_pair {s : State} {x m : Nat} (full : Full s x)
    (hsqrt : x.sqrt = m) (hnext : (x + 1).sqrt = m) (hm : 0 < m) :
    Full (run (m + 1) s) (x + m + 1) := by
  let t := run (m - 1 + 1) s
  have ht : Descending t x m (m - 1) := descending_from_full full hsqrt (m - 1) (by omega)
  have cur : t.current = x + 1 := by have := ht.1; omega
  have seen (y : Nat) : y ∈ t.seen ↔ y ≤ x + m := by rw [ht.2]; omega
  have prev : t.current - 1 ∈ t.seen := by rw [seen, cur]; omega
  have hr : run (m + 1) s = step t := by
    exact congrArg (fun j => step (run j s)) (show m = m - 1 + 1 by omega)
  rw [hr, jump t prev, cur, hnext]
  constructor
  · exact Nat.add_right_comm x 1 m
  · intro y
    simp only [List.mem_cons, seen]
    omega

/- The parameter k labels the two runs of length k + 2. -/
def first (k : Nat) : Nat := k * k + 5 * k + 4
def second (k : Nat) : Nat := first k + (k + 2) + 1

private theorem next_first (k : Nat) : first (k + 1) = second k + (k + 2) + 1 := by
  simp only [first, second, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem first_sqrt (k : Nat) : (first k).sqrt = k + 2 := by
  apply sqrt_of_bounds <;>
    simp only [first, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.reduceMul] <;> omega

private theorem first_next_sqrt (k : Nat) : (first k + 1).sqrt = k + 2 := by
  apply sqrt_of_bounds <;>
    simp only [first, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.reduceMul] <;> omega

private theorem second_sqrt (k : Nat) : (second k).sqrt = k + 2 := by
  apply sqrt_of_bounds <;>
    simp only [first, second, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.reduceMul] <;> omega

private theorem second_next_sqrt (k : Nat) : (second k + 1).sqrt = k + 2 := by
  apply sqrt_of_bounds <;>
    simp only [first, second, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.reduceMul] <;> omega

private theorem state_one : state 1 = ⟨1, [1, 0]⟩ := rfl

private theorem state_two : state 2 = ⟨2, [2, 1, 0]⟩ := by
  rw [show 2 = 1 + 1 by decide, state_add (by decide), state_one]
  have hs : (1 : Nat).sqrt = 1 := sqrt_of_bounds (by decide) (by decide)
  change step ⟨1, [1, 0]⟩ = _
  simp [step, hs]

private theorem state_three : state 3 = ⟨3, [3, 2, 1, 0]⟩ := by
  rw [show 3 = 2 + 1 by decide, state_add (by decide), state_two]
  have hs : (2 : Nat).sqrt = 1 := sqrt_of_bounds (by decide) (by decide)
  change step ⟨2, [2, 1, 0]⟩ = _
  simp [step, hs]

private theorem state_four : state 4 = ⟨4, [4, 3, 2, 1, 0]⟩ := by
  rw [show 4 = 3 + 1 by decide, state_add (by decide), state_three]
  have hs : (3 : Nat).sqrt = 1 := sqrt_of_bounds (by decide) (by decide)
  change step ⟨3, [3, 2, 1, 0]⟩ = _
  simp [step, hs]

private theorem full_base : Full (state (first 0)) (first 0) := by
  change Full (state 4) 4
  rw [state_four]
  constructor
  · rfl
  · intro y
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

private theorem boundary_first (k : Nat) : Full (state (first k)) (first k) := by
  induction k with
  | zero => exact full_base
  | succ k ih =>
    have mid : Full (state (second k)) (second k) := by
      rw [show second k = first k + ((k + 2) + 1) by unfold second; omega,
        state_add (by unfold first; omega)]
      exact full_after_pair ih (first_sqrt k) (first_next_sqrt k) (by omega)
    rw [next_first, show second k + (k + 2) + 1 = second k + ((k + 2) + 1) by omega,
      state_add (by unfold second; omega)]
    exact full_after_pair mid (second_sqrt k) (second_next_sqrt k) (by omega)

private theorem boundary_second (k : Nat) : Full (state (second k)) (second k) := by
  rw [show second k = first k + ((k + 2) + 1) by unfold second; omega,
    state_add (by unfold first; omega)]
  exact full_after_pair (boundary_first k) (first_sqrt k) (first_next_sqrt k) (by omega)

theorem initial_values : [a 0, a 1, a 2, a 3, a 4] = [0, 1, 2, 3, 4] := by
  simp [a, state_one, state_two, state_three, state_four]

theorem first_run (k j : Nat) (hj : j < k + 2) :
    a (first k + 1 + j) = first k + (k + 2) - j := by
  have h := (descending_from_full (boundary_first k) (first_sqrt k) j hj).1
  simp only [a, show first k + 1 + j ≠ 0 by omega, if_false]
  rw [show first k + 1 + j = first k + (j + 1) by omega,
    state_add (by unfold first; omega)]
  exact h

theorem second_run (k j : Nat) (hj : j < k + 2) :
    a (second k + 1 + j) = second k + (k + 2) - j := by
  have h := (descending_from_full (boundary_second k) (second_sqrt k) j hj).1
  simp only [a, show second k + 1 + j ≠ 0 by omega, if_false]
  rw [show second k + 1 + j = second k + (j + 1) by omega,
    state_add (by unfold second; omega)]
  exact h

theorem first_singleton (k : Nat) : a (first k) = first k := by
  simpa only [a, show first k ≠ 0 by unfold first; omega, if_false] using (boundary_first k).1

theorem second_singleton (k : Nat) : a (second k) = second k := by
  simpa only [a, show second k ≠ 0 by unfold second; omega, if_false] using (boundary_second k).1

def IsBlock (b l : Nat) : Prop :=
  0 < l ∧ (∀ j, j + 1 < l → a (b + j + 1) < a (b + j)) ∧
    (0 < b → a (b - 1) ≤ a b) ∧ a (b + l - 1) ≤ a (b + l)

private theorem run_is_block {x m : Nat} (hm : 0 < m) (hx : a x = x)
    (run_value : ∀ j < m, a (x + 1 + j) = x + m - j)
    (next : a (x + m + 1) = x + m + 1) : IsBlock (x + 1) m := by
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro j hj
    rw [show x + 1 + j + 1 = x + 1 + (j + 1) by omega, run_value (j + 1) hj,
      run_value j (by omega)]
    omega
  · intro _
    rw [show x + 1 - 1 = x by omega, hx, ← Nat.add_zero (x + 1), run_value 0 hm]
    omega
  · rw [show x + 1 + m - 1 = x + 1 + (m - 1) by omega, run_value (m - 1) (by omega),
      show x + 1 + m = x + m + 1 by omega, next]
    omega

private theorem singleton_is_block {x m : Nat} (hm : 0 < m)
    (run_value : ∀ j < m, a (x + 1 + j) = x + m - j)
    (at_value : a (x + m + 1) = x + m + 1)
    (next : x + m + 1 < a (x + m + 1 + 1)) : IsBlock (x + m + 1) 1 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro _
    rw [show x + m + 1 - 1 = x + 1 + (m - 1) by omega, run_value (m - 1) (by omega),
      at_value]
    omega
  · simpa only [Nat.add_sub_cancel, at_value] using Nat.le_of_lt next

private theorem first_run_block (k : Nat) : IsBlock (first k + 1) (k + 2) :=
  run_is_block (by omega) (first_singleton k) (first_run k) (second_singleton k)

private theorem second_run_block (k : Nat) : IsBlock (second k + 1) (k + 2) :=
  run_is_block (by omega) (second_singleton k) (second_run k) (by
    rw [← next_first]
    exact first_singleton (k + 1))

private theorem middle_singleton_block (k : Nat) : IsBlock (second k) 1 := by
  apply singleton_is_block (show 0 < k + 2 by omega) (first_run k) (second_singleton k)
  change second k < a (second k + 1)
  have h := second_run k 0 (by omega)
  simp only [Nat.add_zero, Nat.sub_zero] at h
  omega

private theorem final_singleton_block (k : Nat) : IsBlock (first (k + 1)) 1 := by
  rw [next_first]
  apply singleton_is_block (show 0 < k + 2 by omega) (second_run k)
  · rw [← next_first]
    exact first_singleton (k + 1)
  · rw [← next_first]
    have h := first_run (k + 1) 0 (by omega)
    simp only [Nat.add_zero, Nat.sub_zero] at h
    omega

private theorem a_initial (n : Nat) (hn : n < 5) : a n = n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [a, state_one, state_two, state_three, state_four]

private theorem initial_block (n : Nat) (hn : n < 5) : IsBlock n 1 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hp
    rw [a_initial _ (by omega), a_initial n hn]
    omega
  · simp only [Nat.add_sub_cancel]
    rw [a_initial n hn]
    by_cases h : n + 1 < 5
    · rw [a_initial _ h]
      omega
    · have h4 : n = 4 := by omega
      subst n
      have hv : a 5 = 6 := first_run 0 0 (by decide)
      rw [show 4 + 1 = 5 by decide, hv]
      decide

private theorem first_gt (k : Nat) : k < first k := by unfold first; omega

private theorem stage_covers (b : Nat) (hb : 4 < b) :
    ∃ k, first k < b ∧ b ≤ first (k + 1) := by
  suffices ∀ k, b ≤ first k → ∃ t, first t < b ∧ b ≤ first (t + 1) from
    this b (by have := first_gt b; omega)
  intro k
  induction k with
  | zero => intro h; change b ≤ 4 at h; omega
  | succ k ih =>
    intro h
    by_cases hk : b ≤ first k
    · exact ih hk
    · exact ⟨k, by omega, h⟩

private theorem desc_at {b l i : Nat} (h : IsBlock b l)
    (hl : b ≤ i) (hi : i + 1 < b + l) : a (i + 1) < a i := by
  have hd := h.2.1 (i - b) (by omega)
  rwa [show b + (i - b) = i by omega] at hd

private theorem eq_of_cover {b l c m : Nat} (h : IsBlock b l) (hc : IsBlock c m)
    (hlo : c ≤ b) (hhi : b < c + m) : b = c ∧ l = m := by
  have eq : b = c := by
    by_cases heq : b = c
    · exact heq
    · have dec := desc_at hc (i := b - 1) (by omega) (by omega)
      have asc := h.2.2.1 (by omega)
      rw [show b - 1 + 1 = b by omega] at dec
      exact False.elim (Nat.not_le_of_gt dec asc)
  subst c
  constructor
  · rfl
  · by_cases ht : l < m
    · have dec := desc_at hc (i := b + l - 1) (by have := h.1; omega) (by have := h.1; omega)
      rw [show b + l - 1 + 1 = b + l by have := h.1; omega] at dec
      exact False.elim (Nat.not_le_of_gt dec h.2.2.2)
    · by_cases hs : m < l
      · have dec := desc_at h (i := b + m - 1) (by have := hc.1; omega) (by have := hc.1; omega)
        rw [show b + m - 1 + 1 = b + m by have := hc.1; omega] at dec
        exact False.elim (Nat.not_le_of_gt dec hc.2.2.2)
      · omega

/-- Five initial singleton blocks, followed at each stage by lengths k+2, 1, k+2, 1. -/
theorem maximal_decreasing_blocks (b l : Nat) :
    IsBlock b l ↔ (b < 5 ∧ l = 1) ∨ ∃ k,
      (b = first k + 1 ∧ l = k + 2) ∨ (b = second k ∧ l = 1) ∨
      (b = second k + 1 ∧ l = k + 2) ∨ (b = first (k + 1) ∧ l = 1) := by
  constructor
  · intro h
    by_cases hb : b < 5
    · exact Or.inl ⟨hb, (eq_of_cover h (initial_block b hb) (by omega) (by omega)).2⟩
    · obtain ⟨k, lo, hi⟩ := stage_covers b (by omega)
      right
      refine ⟨k, ?_⟩
      have mid : second k = first k + (k + 2) + 1 := rfl
      have fin := next_first k
      by_cases h1 : b < second k
      · exact Or.inl (eq_of_cover h (first_run_block k) (by omega) (by omega))
      · by_cases h2 : b = second k
        · exact Or.inr (Or.inl (eq_of_cover h (middle_singleton_block k) (by omega) (by omega)))
        · by_cases h3 : b < first (k + 1)
          · exact Or.inr (Or.inr (Or.inl (eq_of_cover h (second_run_block k) (by omega) (by omega))))
          · exact Or.inr (Or.inr (Or.inr (eq_of_cover h (final_singleton_block k) (by omega) (by omega))))
  · rintro (⟨hb, rfl⟩ | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact initial_block b hb
    · exact first_run_block k
    · exact middle_singleton_block k
    · exact second_run_block k
    · exact final_singleton_block k

#print axioms maximal_decreasing_blocks

end A399084
