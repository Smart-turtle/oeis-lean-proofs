import Lean
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The greedy sequence of OEIS A342367
https://oeis.org/A342367

This file verifies the decimal and greedy parts in Core Lean. The final
Dirichlet module supplies the theorem about arbitrarily large primes ending
with the ten-digit block 0123456789.
-/
namespace A342367Core

/-- A decimal digit genuinely occurs, rather than being a leading padding zero. -/
def Digit (d n : Nat) : Prop :=
  ∃ k, 10 ^ k ≤ n ∧ (n / 10 ^ k) % 10 = d

def CoversAllDigits (n : Nat) : Prop :=
  ∀ d < 10, Digit d n

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Plenty : Prop :=
  ∀ B, ∃ p, B < p ∧ Prime p ∧ CoversAllDigits p

def Related (x y : Nat) : Prop :=
  x.Coprime y ∧ ∃ d, Digit d x ∧ Digit d y

def Eligible (a : Nat → Nat) (n m : Nat) : Prop :=
  0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ Related (a n) m

/-- The OEIS rule, with its initial term at index 0. -/
def Greedy (a : Nat → Nat) : Prop :=
  a 0 = 1 ∧ ∀ n, Eligible a n (a (n + 1)) ∧
    ∀ m, Eligible a n m → a (n + 1) ≤ m

private theorem coprimeOfNotDvd {p x : Nat} (hp : Prime p) (hn : ¬ p ∣ x) :
    x.Coprime p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 _ (Nat.gcd_dvd_right x p) with h | h
  · exact h
  · exact False.elim (hn (h ▸ Nat.gcd_dvd_left x p))

private theorem sharedWithAll {x p : Nat} (hx : 0 < x) (hp : CoversAllDigits p) :
    ∃ d, Digit d x ∧ Digit d p := by
  refine ⟨x % 10, ⟨0, ?_, by simp⟩, hp _ (Nat.mod_lt _ (by decide))⟩
  simpa using (show 1 ≤ x by omega)

private theorem positive {a : Nat → Nat} (ha : Greedy a) : ∀ n, 0 < a n
  | 0 => by rw [ha.1]; decide
  | n+1 => (ha.2 n).1.1

private theorem injective {a : Nat → Nat} (ha : Greedy a) : Function.Injective a := by
  intro i j hij
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · cases j with
    | zero => omega
    | succ j => exact False.elim ((ha.2 j).1.2.1 i (by omega) hij)
  · exact eq
  · cases i with
    | zero => omega
    | succ i => exact False.elim ((ha.2 i).1.2.1 j (by omega) hij.symm)

private theorem prefixBound (a : Nat → Nat) (N : Nat) :
    ∃ B, ∀ i < N, a i ≤ B := by
  induction N with
  | zero => exact ⟨0, fun i h => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B (a N), ?_⟩
    intro i hi
    by_cases he : i = N
    · subst i; omega
    · have := h i (by omega)
      omega

private theorem eventuallyAbove (a : Nat → Nat) (ha : Function.Injective a) (B : Nat) :
    ∃ N, ∀ n ≥ N, B < a n := by
  classical
  have tailAvoid : ∀ v, ∃ N, ∀ n ≥ N, a n ≠ v := by
    intro v
    by_cases hv : ∃ n, a n = v
    · obtain ⟨i, hi⟩ := hv
      refine ⟨i+1, ?_⟩
      intro n hn he
      have := ha (he.trans hi.symm)
      omega
    · exact ⟨0, fun n _ he => hv ⟨n, he⟩⟩
  induction B with
  | zero =>
    obtain ⟨N,hN⟩ := tailAvoid 0
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := tailAvoid (B+1)
    exact ⟨max N M, fun n hn => by
      have := hN n (by omega)
      have := hM n (by omega)
      omega⟩

private theorem visited {a : Nat → Nat} (ha : Greedy a) {m : Nat}
    (hm : 0 < m) (frequent : ∀ N, ∃ n, N ≤ n ∧ Related (a n) m) :
    ∃ n, a n = m := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨N,hN⟩ := eventuallyAbove a (injective ha) m
  obtain ⟨n,hn,rel⟩ := frequent N
  have hlo := hN (n+1) (by omega)
  have hhi := (ha.2 n).2 m ⟨hm, fun i _ he => missing ⟨i,he⟩, rel⟩
  omega

/-- Every prime featuring all ten digits must be used by the greedy sequence. -/
theorem usesAllDigitPrime {a : Nat → Nat} (ha : Greedy a) {p : Nat}
    (prime : Prime p) (digits : CoversAllDigits p) : ∃ n, a n = p := by
  apply visited ha (by have := prime.1; omega)
  intro N
  by_cases hd : p ∣ a N
  · have hc := (ha.2 N).1.2.2.1
    have hd' : ¬ p ∣ a (N+1) := by
      intro hbad
      have hh := Nat.dvd_gcd hd hbad
      rw [hc] at hh
      have := Nat.le_of_dvd (by decide : 0 < 1) hh
      have := prime.1
      omega
    exact ⟨N+1, by omega, coprimeOfNotDvd prime hd',
      sharedWithAll (positive ha _) digits⟩
  · exact ⟨N, Nat.le_refl _, coprimeOfNotDvd prime hd,
      sharedWithAll (positive ha _) digits⟩

theorem permutation_of_greedy (many : Plenty) {a : Nat → Nat} (ha : Greedy a) :
    (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  refine ⟨positive ha, injective ha, ?_⟩
  intro m hm
  apply visited ha hm
  intro N
  obtain ⟨B,hB⟩ := prefixBound a N
  obtain ⟨p, hlarge, hp, hall⟩ := many (max B m)
  obtain ⟨n,he⟩ := usesAllDigitPrime ha hp hall
  have hn : N ≤ n := by
    apply Classical.byContradiction
    intro hlt
    have := hB n (by omega)
    omega
  have hnot : ¬ p ∣ m := by
    intro h
    have := Nat.le_of_dvd hm h
    omega
  refine ⟨n, hn, ?_⟩
  rw [he]
  obtain ⟨d, hd, hd'⟩ := sharedWithAll hm hall
  exact ⟨(coprimeOfNotDvd hp hnot).symm, d, hd', hd⟩

/-- Every number above 10^10 with the prescribed ten-digit tail has all digits. -/
theorem coversOfRemainder {p : Nat} (hbig : 10000000000 ≤ p)
    (hr : p % 10000000000 = 123456789) : CoversAllDigits p := by
  intro d hd
  let k := 9 - d
  have hk : k + 1 ≤ 10 := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · have hp := Nat.pow_le_pow_right (show (0 : Nat) < 10 by decide)
      (show k ≤ 10 by omega)
    change (10 : Nat) ^ 10 ≤ p at hbig
    omega
  have place : (10 : Nat) ^ 10 = (10 ^ k) * (10 * 10 ^ (10 - (k + 1))) := by
    calc
      (10 : Nat) ^ 10 = 10 ^ (k + 1 + (10 - (k + 1))) := by
        exact congrArg (fun n : Nat => (10 : Nat) ^ n) (by omega)
      _ = _ := by rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have numEq : p = 10 ^ k * (10 * (10 ^ (10 - (k+1)) * (p / 10000000000))) + 123456789 := by
    have H := Nat.div_add_mod p 10000000000
    rw [hr] at H
    change (10 : Nat) ^ 10 * (p / 10000000000) + 123456789 = p at H
    rw [place] at H
    simpa only [Nat.mul_assoc] using H.symm
  rw [numEq]
  rw [Nat.mul_add_div (Nat.pow_pos (show 0 < (10 : Nat) by decide)), Nat.add_mod]
  simp only [Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private def Admissible (x : Nat) (seen : List Nat) (m : Nat) : Prop :=
  0 < m ∧ m ∉ seen ∧ Related x m

private theorem listBound (seen : List Nat) : ∃ B, ∀ m ∈ seen, m ≤ B := by
  induction seen with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max x B, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with h | h
    · omega
    · have := hB m h
      omega

private theorem existsAdmissible (many : Plenty) (x : Nat) (hx : 0 < x) (seen : List Nat) :
    ∃ m, Admissible x seen m := by
  obtain ⟨B,hB⟩ := listBound seen
  obtain ⟨p,hlarge,hp,hdigits⟩ := many (max B x)
  refine ⟨p, by omega, ?_, ?_⟩
  · intro h
    have := hB p h
    omega
  · refine ⟨coprimeOfNotDvd hp ?_, sharedWithAll hx hdigits⟩
    intro h
    have := Nat.le_of_dvd hx h
    omega

private theorem existsMinimum (P : Nat → Prop) (hex : ∃ m, P m) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  obtain ⟨n,hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m,hmn,hm⟩ := h
      exact ih m hmn hm
    · refine ⟨n,hn,?_⟩
      intro m hm
      apply Classical.byContradiction
      intro hh
      exact h ⟨m, by omega, hm⟩

private noncomputable def next (many : Plenty) (x : Nat) (seen : List Nat) : Nat :=
  if hx : 0 < x
    then Classical.choose (existsMinimum _ (existsAdmissible many x hx seen))
    else 1

private theorem next_spec (many : Plenty) (x : Nat) (seen : List Nat) (hx : 0 < x) :
    Admissible x seen (next many x seen) ∧
      ∀ m, Admissible x seen m → next many x seen ≤ m := by
  unfold next
  rw [dif_pos hx]
  exact Classical.choose_spec (existsMinimum _ (existsAdmissible many x hx seen))

private noncomputable def state (many : Plenty) : Nat → Nat × List Nat
  | 0 => (1, [1])
  | k+1 =>
    let old := state many k
    let v := next many old.1 old.2
    (v, v :: old.2)

noncomputable def sequence (many : Plenty) (n : Nat) : Nat := (state many n).1

private theorem positiveState (many : Plenty) : ∀ k, 0 < sequence many k := by
  intro k
  induction k with
  | zero => change 0 < 1; decide
  | succ k ih => exact (next_spec many (state many k).1 (state many k).2 ih).1.1

private theorem memState (many : Plenty) (x k : Nat) :
    x ∈ (state many k).2 ↔ ∃ i, i ≤ k ∧ sequence many i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [state] at h
      exact ⟨0, by omega, h.symm⟩
    · rintro ⟨i,hi,he⟩
      have : i = 0 := by omega
      subst i
      simpa [sequence, state] using he.symm
  | succ k ih =>
    change x ∈ sequence many (k+1) :: (state many k).2 ↔
      ∃ i, i ≤ k+1 ∧ sequence many i = x
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | ht
      · exact ⟨k+1, Nat.le_refl _, he.symm⟩
      · obtain ⟨i,hi,hx⟩ := ih.mp ht
        exact ⟨i, by omega, hx⟩
    · rintro ⟨i,hi,hx⟩
      apply List.mem_cons.mpr
      by_cases he : i = k+1
      · subst i
        exact Or.inl hx.symm
      · exact Or.inr (ih.mpr ⟨i, by omega, hx⟩)

theorem sequence_obeys_greedy (many : Plenty) : Greedy (sequence many) := by
  refine ⟨rfl, ?_⟩
  intro n
  have hnext := next_spec many (state many n).1 (state many n).2 (positiveState many n)
  change Eligible (sequence many) n (next many (state many n).1 (state many n).2) ∧
    ∀ m, Eligible (sequence many) n m → next many (state many n).1 (state many n).2 ≤ m
  have equivalent (m : Nat) :
      Eligible (sequence many) n m ↔ Admissible (state many n).1 (state many n).2 m := by
    change (0 < m ∧ (∀ i ≤ n, sequence many i ≠ m) ∧ Related (state many n).1 m) ↔
      (0 < m ∧ m ∉ (state many n).2 ∧ Related (state many n).1 m)
    constructor
    · rintro ⟨hm,fresh,rel⟩
      refine ⟨hm, ?_, rel⟩
      intro member
      obtain ⟨i,hi,he⟩ := (memState many m n).mp member
      exact fresh i hi he
    · rintro ⟨hm,fresh,rel⟩
      exact ⟨hm, fun i hi he => fresh ((memState many m n).mpr ⟨i,hi,he⟩), rel⟩
  exact ⟨(equivalent _).mpr hnext.1, fun m hm => hnext.2 m ((equivalent m).mp hm)⟩

theorem canonical_permutation (many : Plenty) :
    (∀ n, 0 < sequence many n) ∧ Function.Injective (sequence many) ∧
      ∀ m, 0 < m → ∃ n, sequence many n = m :=
  permutation_of_greedy many (sequence_obeys_greedy many)

end A342367Core

#print axioms A342367Core.permutation_of_greedy
#print axioms A342367Core.coversOfRemainder

#print axioms A342367Core.canonical_permutation

namespace A342367

/-- Dirichlet's theorem gives arbitrarily large primes with a fixed
ten-place decimal suffix. The padded suffix 0123456789 shows all digits. -/
theorem unboundedAllDigitPrimes : A342367Core.Plenty := by
  intro B
  have hcop : Nat.Coprime 123456789 10000000000 := by decide
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 10000000000)
      (show (10000000000 : Nat) ≠ 0 by decide) hcop
  have hr : p % 10000000000 = 123456789 := by
    exact hmod
  refine ⟨p, by omega, ⟨hp.one_lt, ?_⟩, A342367Core.coversOfRemainder (by omega) hr⟩
  intro d hd
  exact (Nat.dvd_prime hp).mp hd

/-- OEIS A342367, indexed from zero. -/
noncomputable def sequence : Nat → Nat := A342367Core.sequence unboundedAllDigitPrimes

theorem sequence_obeys_greedy : A342367Core.Greedy sequence :=
  A342367Core.sequence_obeys_greedy unboundedAllDigitPrimes

/-- The original A342367 conjecture. -/
theorem conjecture :
    (∀ n, 0 < sequence n) ∧ Function.Injective sequence ∧
      ∀ m, 0 < m → ∃ n, sequence n = m :=
  A342367Core.canonical_permutation unboundedAllDigitPrimes

end A342367

#print axioms A342367.conjecture
