import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Range refutation for OEIS A350444, https://oeis.org/A350444.

The claim is impossible for any positive distinct sequence starting with 1
in which adjacent terms share at most one distinct digit. The recurrence's
exact rule of one common digit implies this adjacency property.
-/

namespace A350444

/-- Membership in OEIS A115853, whose entries repeat every digit present. -/
def repeated (m : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 m, 1 < (Nat.digits 10 m).count d

def oneSharedAtMost (x y : ℕ) : Prop :=
  ∀ d e, d ∈ Nat.digits 10 x → d ∈ Nat.digits 10 y →
    e ∈ Nat.digits 10 x → e ∈ Nat.digits 10 y → d = e

private def targets : Finset ℕ :=
  {1023456789, 1023456798, 1023456879, 1023456897, 1023456978,
   1023456987, 1023457689, 1023457698, 1023457869, 1023457896}

private theorem target_properties {m : ℕ} (hm : m ∈ targets) :
    1 < m ∧ (∀ d < 10, d ∈ Nat.digits 10 m) ∧ ¬ repeated m := by
  simp only [targets, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, ?_, ?_⟩
  all_goals first
    | intro d hd
      interval_cases d <;> decide
    | intro ha
      have := ha 1 (by decide)
      exact (by decide : ¬ 1 < _) this

private theorem at_most_nine {x m : ℕ} (hx : 0 < x) (hn : ¬ repeated x)
    (hshared : oneSharedAtMost x m) (hm : ∀ d < 10, d ∈ Nat.digits 10 m) : x ≤ 9 := by
  have hex : ∃ d ∈ Nat.digits 10 x, (Nat.digits 10 x).count d ≤ 1 := by
    by_contra h
    apply hn
    intro d hd
    exact Nat.lt_of_not_ge (fun hh => h ⟨d, hd, hh⟩)
  obtain ⟨d, hd, hcount⟩ := hex
  have hlen : (Nat.digits 10 x).length ≤ 1 := by
    have hall : ∀ e ∈ Nat.digits 10 x, d = e := by
      intro e he
      exact hshared d e hd (hm d (Nat.digits_lt_base (by decide) hd))
        he (hm e (Nat.digits_lt_base (by decide) he))
    simpa only [List.count_eq_length.mpr hall] using hcount
  have hb := (Nat.digits_length_le_iff (b := 10) (k := 1) (by decide) x).mp hlen
  omega

/-- The claimed range of A350444 is incompatible with its adjacency rule.
This uses a weaker rule than the full greedy recursion. -/
theorem disproof {a : ℕ → ℕ} (hseed : a 1 = 1)
    (hpositive : ∀ n, 1 ≤ n → 0 < a n)
    (hinj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
    (hadj : ∀ n, 1 ≤ n → oneSharedAtMost (a n) (a (n + 1))) :
    ¬ (∀ m, 0 < m → ((∃ n, 1 ≤ n ∧ a n = m) ↔ ¬ repeated m)) := by
  classical
  intro hrange
  have hw (m : ℕ) (hm : m ∈ targets) : ∃ n, 1 ≤ n ∧ a n = m := by
    obtain ⟨hsmall, _, hnr⟩ := target_properties hm
    exact (hrange m (by omega)).mpr hnr
  let n (m : ℕ) := if h : m ∈ targets then (hw m h).choose else 0
  have hn (m : ℕ) (hm : m ∈ targets) : 1 ≤ n m ∧ a (n m) = m := by
    simpa only [n, dif_pos hm] using (hw m hm).choose_spec
  have hnp (m : ℕ) (hm : m ∈ targets) : 1 ≤ n m - 1 := by
    have hne : n m ≠ 1 := by
      intro hone
      have hnm := (hn m hm).2
      rw [hone, hseed] at hnm
      have := (target_properties hm).1
      omega
    have hb := (hn m hm).1
    omega
  let predecessor (m : ℕ) := a (n m - 1)
  have hmapped : Set.MapsTo predecessor (targets : Set ℕ) (Finset.Icc 1 9 : Finset ℕ) := by
    intro m hm
    change m ∈ targets at hm
    have hp := hpositive _ (hnp m hm)
    have ht := (hrange _ hp).mp ⟨_, hnp m hm, rfl⟩
    have hs := hadj _ (hnp m hm)
    rw [show n m - 1 + 1 = n m by have := hnp m hm; omega, (hn m hm).2] at hs
    exact Finset.mem_Icc.mpr ⟨hp, at_most_nine hp ht hs (target_properties hm).2.1⟩
  have hinj' : (targets : Set ℕ).InjOn predecessor := by
    intro m hm m' hm' heq
    change m ∈ targets at hm
    change m' ∈ targets at hm'
    have hne := hinj _ _ (hnp m hm) (hnp m' hm') heq
    have he : n m = n m' := by
      have := hnp m hm
      have := hnp m' hm'
      omega
    rw [← (hn m hm).2, ← (hn m' hm').2, he]
  have hcard := Finset.card_le_card_of_injOn predecessor hmapped hinj'
  change targets.card ≤ (Finset.Icc 1 9 : Finset ℕ).card at hcard
  rw [show targets.card = 10 by decide, show (Finset.Icc 1 9 : Finset ℕ).card = 9 by decide] at hcard
  omega

/-- Mathematica counts occurrences in the candidate whose digit is in the
set of digits of the preceding term. -/
def mathematicaMatches (previous candidate : ℕ) : ℕ :=
  ((Nat.digits 10 candidate).filter fun d => decide (d ∈ Nat.digits 10 previous)).length

/-- Python sums, over the digits of the candidate with multiplicity, their
counts in the preceding term. -/
def pythonMatches (previous candidate : ℕ) : ℕ :=
  ((Nat.digits 10 candidate).map fun d => (Nat.digits 10 previous).count d).sum

private theorem eq_of_mem_length_one {l : List ℕ} (h : l.length = 1)
    {d e : ℕ} (hd : d ∈ l) (he : e ∈ l) : d = e := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
  simpa only [List.mem_singleton] using (List.mem_singleton.mp hd).trans (List.mem_singleton.mp he).symm

theorem mathematica_adjacency {x y : ℕ} (h : mathematicaMatches x y = 1) :
    oneSharedAtMost x y := by
  intro d e hdx hdy hex hey
  exact eq_of_mem_length_one h
    (List.mem_filter.mpr ⟨hdy, decide_eq_true_eq.mpr hdx⟩)
    (List.mem_filter.mpr ⟨hey, decide_eq_true_eq.mpr hex⟩)

theorem python_adjacency {x y : ℕ} (h : pythonMatches x y = 1) :
    oneSharedAtMost x y := by
  intro d e hdx hdy hex hey
  let matchedDigits := (Nat.digits 10 y).flatMap fun c => (Nat.digits 10 x).filter (· == c)
  have hlength : matchedDigits.length = 1 := by
    simpa only [matchedDigits, List.length_flatMap, ← List.count_eq_length_filter, pythonMatches] using h
  exact eq_of_mem_length_one hlength
    (List.mem_flatMap.mpr ⟨d, hdy, List.mem_filter.mpr ⟨hdx, by simp⟩⟩)
    (List.mem_flatMap.mpr ⟨e, hey, List.mem_filter.mpr ⟨hex, by simp⟩⟩)

/-- The one-based least-unused positive recursion, parameterized by the
matching-count convention of either program printed by the OEIS. -/
def Greedy (matchCount : ℕ → ℕ → ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 ≤ n → IsLeast {m | 0 < m ∧
    (∀ j, 1 ≤ j → j ≤ n → a j ≠ m) ∧ matchCount (a n) m = 1} (a (n + 1))

private theorem disproof_of_greedy {matchCount : ℕ → ℕ → ℕ}
    (adj : ∀ {x y}, matchCount x y = 1 → oneSharedAtMost x y)
    {a : ℕ → ℕ} (h : Greedy matchCount a) :
    ¬ (∀ m, 0 < m → ((∃ n, 1 ≤ n ∧ a n = m) ↔ ¬ repeated m)) := by
  apply disproof h.1
  · intro n hn
    by_cases h1 : n = 1
    · simp [h1, h.1]
    have hs := (h.2 (n - 1) (by omega)).1.1
    rwa [show n - 1 + 1 = n by omega] at hs
  · intro i j hi hj heq
    rcases Nat.lt_trichotomy i j with hij | hij | hji
    · have hnot := (h.2 (j - 1) (by omega)).1.2.1 i hi (by omega)
      exact False.elim (hnot (by rwa [show j - 1 + 1 = j by omega]))
    · exact hij
    · have hnot := (h.2 (i - 1) (by omega)).1.2.1 j hj (by omega)
      exact False.elim (hnot (by rw [show i - 1 + 1 = i by omega, heq]))
  · intro n hn
    exact adj (h.2 n hn).1.2.2

theorem disproof_mathematica {a : ℕ → ℕ} (h : Greedy mathematicaMatches a) :
    ¬ (∀ m, 0 < m → ((∃ n, 1 ≤ n ∧ a n = m) ↔ ¬ repeated m)) :=
  disproof_of_greedy mathematica_adjacency h

theorem disproof_python {a : ℕ → ℕ} (h : Greedy pythonMatches a) :
    ¬ (∀ m, 0 < m → ((∃ n, 1 ≤ n ∧ a n = m) ↔ ¬ repeated m)) :=
  disproof_of_greedy python_adjacency h

end A350444

#print axioms A350444.disproof_mathematica
#print axioms A350444.disproof_python
