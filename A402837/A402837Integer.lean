import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace A402837Order

def cost : List Nat → List Nat → Nat
  | p :: ps, e :: es => p ^ e * cost ps es
  | _, _ => 1

def insertExp (d : Nat) : List Nat → List Nat
  | [] => [d]
  | e :: es => if d ≥ e then d :: e :: es else e :: insertExp d es

theorem swap_bound {p q e d : Nat} (hp : p ≤ q) (hd : d ≤ e) :
    p^e * q^d ≤ p^d * q^e := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.pow_add, Nat.pow_add]
  have h := Nat.mul_le_mul_left (p^d*q^d) (Nat.pow_le_pow_left hp u)
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem insert_bound (ps es : List Nat) (d : Nat) (hs : ps.Pairwise (· ≤ ·))
    (hlen : es.length + 1 ≤ ps.length) :
    cost ps (insertExp d es) ≤ cost ps (d :: es) := by
  induction es generalizing ps with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      cases ps with
      | nil => simp at hlen
      | cons q qs =>
        by_cases h : d ≥ e
        · simp [insertExp, h]
        · have hs' := (List.pairwise_cons.mp hs).2
          have hpq := (List.pairwise_cons.mp hs).1 q (by simp)
          have hi := ih (q :: qs) hs' (by simpa using Nat.le_of_succ_le_succ hlen)
          simp only [insertExp, if_neg h, cost]
          calc
            _ ≤ p ^ e * (q ^ d * cost qs es) := Nat.mul_le_mul_left _ hi
            _ ≤ _ := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (swap_bound hpq (by omega))

private theorem length_insert (es : List Nat) (d : Nat) : (insertExp d es).length = es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [insertExp]; split <;> simp [ih]

private theorem length_sort (es : List Nat) : (es.foldr insertExp []).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.foldr,length_insert,ih]

/-- Sorting the exponents in decreasing order minimizes the product at fixed
    increasing prime bases (the lemma also holds for arbitrary ordered bases). -/
theorem rearrangement (ps es : List Nat) (hs : ps.Pairwise (· ≤ ·)) (hn : es.length ≤ ps.length) :
    cost ps (es.foldr insertExp []) ≤ cost ps es := by
  induction es generalizing ps with
  | nil => exact Nat.le_refl _
  | cons d es ih =>
    cases ps with
    | nil => simp at hn
    | cons p ps =>
      have ht := ih ps (List.pairwise_cons.mp hs).2 (Nat.le_of_succ_le_succ hn)
      exact Nat.le_trans (insert_bound _ (es.foldr insertExp []) d hs (by simpa [length_sort] using hn)) (Nat.mul_le_mul_left _ ht)

end A402837Order

namespace A402837Order

/-- An increasing list of primes occupies increasing positions in the prime list.
    If one skips its natural index, the last prime is at least the next prime. -/
theorem prime_index_bounds (t : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i, i ≤ t → Nat.Prime (p i))
    (hinc : ∀ i, i < t → p i < p (i+1)) :
    (∀ i, i ≤ t → Nat.nth Nat.Prime i ≤ p i) ∧
    ((∃ i, i ≤ t ∧ p i ≠ Nat.nth Nat.Prime i) → Nat.nth Nat.Prime (t+1) ≤ p t) := by
  let idx i := Nat.count Nat.Prime (p i)
  have step (i) (hi : i < t) : idx i < idx (i+1) :=
    Nat.count_strict_mono (hp i (by omega)) (hinc i hi)
  have gap (i k : ℕ) (h : i+k ≤ t) : idx i+k ≤ idx (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep := step (i+k) (by omega)
      change idx i + (k + 1) ≤ idx (i + (k + 1))
      rw [← Nat.add_assoc i k 1]
      omega
  have bound (i) (hi : i ≤ t) : i ≤ idx i := by
    have hh := gap 0 i (by simpa using hi)
    simp only [Nat.zero_add] at hh
    omega
  have recover (i) (hi : i ≤ t) : Nat.nth Nat.Prime (idx i) = p i := Nat.nth_count (hp i hi)
  have mono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  refine ⟨fun i hi => (mono (bound i hi)).trans_eq (recover i hi), ?_⟩
  rintro ⟨i,hi,hne⟩
  have hne' : i ≠ idx i := fun h => hne ((recover i hi).symm.trans (congrArg (Nat.nth Nat.Prime) h.symm))
  have h := gap i (t-i) (by omega)
  rw [show i+(t-i)=t by omega] at h
  have := bound i hi
  exact (mono (show t+1 ≤ idx t by omega)).trans_eq (recover t (by omega))

end A402837Order

namespace A402837Source

def bases (n : ℕ) : List ℕ := n.primeFactors.sort (· ≤ ·)

def exponents (n : ℕ) : List ℕ := (bases n).map (fun p => n.factorization p)

def product : List ℕ → List ℕ → ℕ
  | p :: ps, e :: es => p^e * product ps es
  | _, _ => 1

private theorem prod_map (ps : List ℕ) (f : ℕ → ℕ) :
    product ps (ps.map f) = (ps.map fun p => p^(f p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [product, ih]

theorem source_representation (n : ℕ) (hn : n ≠ 0) :
    product (bases n) (exponents n) = n ∧
    (bases n).Pairwise (· < ·) ∧
    (∀ p ∈ bases n, p.Prime) ∧ (∀ e ∈ exponents n, 0 < e) := by
  refine ⟨?_, n.primeFactors.sortedLT_sort.pairwise, ?_, ?_⟩
  · rw [exponents, prod_map, bases, ← List.prod_toFinset (fun p => p ^ n.factorization p) (n.primeFactors.sort_nodup (· ≤ ·))]
    simpa [bases, Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hn)
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_sort _ |>.mp hp)
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have h : p ∈ n.primeFactors := (Finset.mem_sort _).mp hp
    exact (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h)

end A402837Source
namespace A402837Order
open A402837Source

theorem cost_mono (xs ys es : List ℕ) (hL : xs.length = ys.length)
    (h : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    cost xs es ≤ cost ys es := by
  induction xs generalizing ys es with
  | nil => cases ys <;> simp_all [cost]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hL
    | cons y ys =>
      cases es with
      | nil => simp [cost]
      | cons e es =>
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (h 0 (by simp) (by simp)) _)
          (ih ys es (by simpa using hL) (fun i hi hj => h (i+1) (by simpa) (by simpa)))

theorem cost_eq_product (ps es : List ℕ) : cost ps es = product ps es := by
  induction ps generalizing es with
  | nil => rfl
  | cons p ps ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [cost,product,ih]

noncomputable def primeRow (t : Nat) (skip : Bool) : List ℕ := List.ofFn fun i : Fin (t+1) =>
  Nat.nth Nat.Prime (if skip && (i.val == t) then i.val+1 else i.val)

theorem min_integer (n t : ℕ) (hzero : n ≠ 0) (hl : (bases n).length = t+1) (skip : Bool)
    (hskip : skip = true → ∃ i : Fin (t+1), (bases n)[i.val]'(by omega) ≠ Nat.nth Nat.Prime i.val) :
    cost (primeRow t skip) ((exponents n).foldr insertExp []) ≤ n := by
  obtain ⟨hrep,horder,hpr,_⟩ := source_representation n hzero
  let p (i : ℕ) := (bases n)[i]?.getD 0
  have hp (i : ℕ) (hi : i ≤ t) : p i = (bases n)[i]'(by omega) := by simp [p, show i < (bases n).length by omega]
  obtain ⟨hbound,hgap⟩ := prime_index_bounds t p (fun i hi => by
    rw [hp i hi]; exact hpr _ (List.getElem_mem ..)) (fun i hi => by
    rw [hp i (by omega),hp (i+1) (by omega)]
    exact List.pairwise_iff_getElem.mp horder _ _ _ _ (by omega))
  have hle : cost (primeRow t skip) ((exponents n).foldr insertExp []) ≤
      cost (bases n) ((exponents n).foldr insertExp []) := by
    apply cost_mono
    · simp [primeRow, hl]
    · intro i hi hj
      have hit : i ≤ t := by omega
      rw [← hp i hit]
      simp only [primeRow,List.getElem_ofFn]
      split
      · rename_i hx
        have he : skip = true ∧ i = t := by simpa using hx
        rw [he.2]
        apply hgap
        obtain ⟨j,hj'⟩ := hskip he.1
        exact ⟨j.val, by omega, by simpa [hp j.val (by omega)] using hj'⟩
      · exact hbound i hit
  exact hle.trans ((rearrangement _ _ (horder.imp Nat.le_of_lt) (by simp [exponents])).trans_eq
    ((cost_eq_product _ _).trans hrep))

#print axioms min_integer
end A402837Order

namespace A402837Order
open A402837Source

def firstPrimes : List ℕ := [2,3,5,7,11,13,17,19,23]

theorem firstPrimes_spec (i : ℕ) (hi : i < firstPrimes.length) :
    firstPrimes[i] = Nat.nth Nat.Prime i := by
  have h9 : i < 9 := hi
  have h : ∀ j : Fin 9, firstPrimes[j.val] = Nat.nth Nat.Prime j.val := by
    intro j
    fin_cases j <;> exact (Nat.nth_count (by decide : Nat.Prime _)).symm
  exact h ⟨i,h9⟩

theorem cost_pos (ps es : List ℕ) (hp : ∀ p ∈ ps, 0 < p) : 0 < cost ps es := by
  induction ps generalizing es with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    cases es with
    | nil => exact Nat.one_pos
    | cons e es =>
      exact Nat.mul_pos (Nat.pow_pos (hp p (by simp))) (ih es (fun q hq => hp q (by simp [hq])))

theorem prefix_bound (xs ys es : List ℕ) (hlen : es.length ≤ ys.length)
    (hy : ∀ p ∈ ys, 0 < p)
    (h : ∀ i (hx : i < xs.length) (hy' : i < ys.length), xs[i] ≤ ys[i]) :
    cost xs es ≤ cost ys es := by
  induction xs generalizing ys es with
  | nil => exact cost_pos ys es hy
  | cons x xs ih =>
    cases es with
    | nil => cases ys <;> exact Nat.le_refl _
    | cons e es =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (h 0 (by simp) (by simp)) _)
          (ih ys es (by simpa using hlen) (fun q hq => hy q (by simp [hq]))
            (fun i hi hj => h (i+1) (by simpa) (by simpa)))

theorem compressed_le_input (n t : ℕ) (hz : n ≠ 0) (hl : (bases n).length = t+1) :
    cost firstPrimes ((exponents n).foldr insertExp []) ≤ n := by
  apply Nat.le_trans _ (min_integer n t hz hl false (by simp))
  apply prefix_bound
  · simp [length_sort, exponents, primeRow, hl]
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
  · intro i hx hy
    rw [firstPrimes_spec i hx]
    simp only [primeRow, List.getElem_ofFn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
#print axioms compressed_le_input
end A402837Order

namespace A402837Order
open A402837Source
theorem insert_perm (d : Nat) (es : List Nat) :
    (insertExp d es).Perm (d :: es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [insertExp]
    split
    · rfl
    · exact (ih.cons e).trans (List.Perm.swap d e es)

theorem sort_perm (es : List Nat) : (es.foldr insertExp []).Perm es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact (insert_perm _ _).trans (ih.cons _)

theorem insert_sorted (d : Nat) (es : List Nat) (hs : es.Pairwise (· ≥ ·)) :
    (insertExp d es).Pairwise (· ≥ ·) := by
  induction es with
  | nil => simp [insertExp]
  | cons e es ih =>
    simp only [insertExp]; split
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact Nat.le_trans ((List.pairwise_cons.mp hs).1 _ hx) h, hs⟩
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih (List.pairwise_cons.mp hs).2⟩
      rcases List.mem_cons.mp ((insert_perm d es).mem_iff.mp hx) with rfl | hx
      · omega
      · exact (List.pairwise_cons.mp hs).1 x hx

theorem sort_sorted (es : List Nat) : (es.foldr insertExp []).Pairwise (· ≥ ·) := by
  induction es with
  | nil => simp
  | cons e es ih => exact insert_sorted _ _ ih

theorem shape_properties (n : ℕ) (hn : n ≠ 0) :
    ((exponents n).foldr insertExp []).Pairwise (· ≥ ·) ∧
    (∀ e ∈ (exponents n).foldr insertExp [], 0 < e) ∧
    ((exponents n).foldr insertExp []).length = (bases n).length := by
  exact ⟨sort_sorted _, fun e he => (source_representation n hn).2.2.2 _ ((sort_perm _).mem_iff.mp he),
    by simp [length_sort, exponents]⟩
end A402837Order
