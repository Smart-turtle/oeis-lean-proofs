import A402837Integer
import A402837FiniteBase
import Mathlib.Tactic.IntervalCases

namespace A402837Bounds
open A402837Source A402837Order
open A402837Finite (defective compressed poweredProduct)

def shape (n : Nat) := (exponents n).foldr insertExp []
def skips (n : Nat) : Prop := ∃ i : Fin (bases n).length, (bases n)[i.val] ≠ Nat.nth Nat.Prime i.val

theorem implementation_same (ps es : List Nat) : poweredProduct ps es = cost ps es := by
  induction ps generalizing es with
  | nil => rfl
  | cons p ps ih => cases es <;> simp [poweredProduct,cost,ih]

theorem compressed_shape (n t : Nat) (hn : n ≠ 0) (hl : (bases n).length = t+1) :
    compressed (shape n) ≤ n := by
  rw [compressed,implementation_same]
  exact compressed_le_input _ _ hn hl

theorem length_bound (n t : Nat) (hn : n ≠ 0) (hl : (bases n).length = t+1) (hB : n ≤ A402837Finite.limit) :
    t < 8 := by
  by_contra!
  have props := shape_properties n hn
  have len : A402837Finite.primes.length ≤ (shape n).length := by
    change 9 ≤ (shape n).length
    change _ ∧ _ ∧ (shape n).length = _ at props
    omega
  have bad := Nat.le_trans (A402837Finite.poweredProduct_ge_prod len (by simp [A402837Finite.primes]) props.2.1)
    ((compressed_shape n t hn hl).trans hB)
  exact (by decide : ¬ A402837Finite.primes.prod ≤ A402837Finite.limit) bad

theorem cost_take (ps es : List Nat) : cost (ps.take es.length) es = cost ps es := by
  induction es generalizing ps with
  | nil => cases ps <;> rfl
  | cons e es ih =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [cost, ih]

theorem cost_concat (ps es : List Nat) (p e : Nat) (hlen : ps.length = es.length) :
    cost (ps++[p]) (es++[e]) = cost ps es * p^e := by
  induction ps generalizing es with
  | nil => cases es <;> simp_all [cost]
  | cons q ps ih =>
    cases es with
    | nil => simp at hlen
    | cons f es => simp [cost, ih es (by simpa using hlen), Nat.mul_assoc]

theorem primeRow_eq (t : Nat) (ht : t < 8) :
    primeRow t true = firstPrimes.take t ++ [firstPrimes[t+1]!] := by
  apply List.ext_getElem
  · simp [primeRow,firstPrimes]; omega
  · intro i hi hj
    have hit : i ≤ t := by simpa only [primeRow,List.length_ofFn] using Nat.le_of_lt_succ (show i < t+1 by simpa [primeRow] using hi)
    simp only [primeRow, List.getElem_ofFn, Bool.true_and]
    by_cases he : i=t
    · subst i
      rw [if_pos (by simp), ← firstPrimes_spec _ (show t+1 < firstPrimes.length by change t+1 < 9; omega)]
      rw [List.getElem_append_right (by simp [firstPrimes])]
      simp [firstPrimes, Nat.min_eq_left (show t ≤ 9 by omega), ht]
    · rw [if_neg (by simpa using he), ← firstPrimes_spec _ (show i < firstPrimes.length by change i < 9; omega)]
      rw [List.getElem_append_left (by simp [firstPrimes]; omega)]
      simp

theorem defective_shape (n t : Nat) (hn : n ≠ 0) (hl : (bases n).length = t+1)
    (hB : n ≤ A402837Finite.limit) (hskip : skips n) : defective (shape n) ≤ n := by
  have ht := length_bound n t hn hl hB
  have hlen : (shape n).length = t+1 := (shape_properties n hn).2.2.trans hl
  have hne : shape n ≠ [] := by intro he; simp [he] at hlen
  have hz : (shape n).dropLast.length = t := by simp [hlen]
  have hprod := min_integer n t hn hl true (by
    intro _
    obtain ⟨j,hj⟩ := hskip
    exact ⟨⟨j.val, by omega⟩, hj⟩)
  change cost (primeRow t true) (shape n) ≤ n at hprod
  rw [primeRow_eq t ht, ← List.dropLast_concat_getLast hne] at hprod
  rw [cost_concat _ _ _ _ (by simp [firstPrimes, hz]; omega)] at hprod
  unfold defective compressed
  rw [implementation_same]
  have last_eq (xs : List Nat) (h : xs ≠ []) : xs.getLast! = xs.getLast h := by
    cases xs with
    | nil => exact (h rfl).elim
    | cons x xs => rfl
  have hx := last_eq (shape n) hne
  rw [hx,hlen]
  change cost firstPrimes (shape n).dropLast * firstPrimes[t+1]! ^ (shape n).getLast hne ≤ n
  rw [← cost_take firstPrimes (shape n).dropLast, hz]
  exact hprod

#print axioms defective_shape
end A402837Bounds


