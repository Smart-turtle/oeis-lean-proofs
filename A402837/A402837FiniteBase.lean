import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

namespace A402837Finite

def limit : Nat := 70761600

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def poweredProduct : List Nat → List Nat → Nat
  | p :: ps, e :: es => p ^ e * poweredProduct ps es
  | _, _ => 1

def compressed (exponents : List Nat) : Nat :=
  poweredProduct primes exponents

def defective (exponents : List Nat) : Nat :=
  let replacement := primes[exponents.length]!
  compressed exponents.dropLast * replacement ^ exponents.getLast!

def insertDescending (d : Nat) : List Nat → List Nat
  | [] => [d]
  | e :: es => if d ≥ e then d :: e :: es else e :: insertDescending d es

def key (exponents : List Nat) : Nat :=
  compressed ((exponents.filter (0 < ·)).foldr insertDescending [])

def subvectors : List Nat → List (List Nat)
  | [] => [[]]
  | e :: es =>
    let tail := subvectors es
    (List.range (e + 1)).flatMap fun d => tail.map (d :: ·)

def contribution (sub : List Nat) : Nat :=
  let bound := (sub.find? (0 < ·)).getD 0
  let total := sub.sum
  ((List.range' 1 bound).filter fun d => sub.all (fun e => e % d == 0)).foldl
    (fun acc d => acc + total / d) 0

def recurrence (known : Nat → Nat) (exponents : List Nat) : Nat :=
  (subvectors exponents).foldl (fun total sub =>
    let weight := contribution sub
    if weight = 0 then total else
      total + weight * known (key (exponents.zipWith (· - ·) sub))) 0

-- Generate each decreasing positive exponent vector that fits the bound.
def enumerate (placeValues : List Nat) (budget maxExponent : Nat) : List (List Nat) :=
  match placeValues with
  | [] => []
  | p :: ps =>
    ((List.range' 1 maxExponent).filter fun e => p ^ e ≤ budget).flatMap fun e =>
      [e] :: (enumerate ps (budget / p ^ e) e).map (e :: ·)

def shapes : List (List Nat) := enumerate primes limit 26

theorem poweredProduct_pos {ps es : List Nat} (hp : ∀ p ∈ ps, 0 < p) :
    0 < poweredProduct ps es := by
  induction ps generalizing es with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    cases es with
    | nil => exact Nat.one_pos
    | cons e es =>
      exact Nat.mul_pos (Nat.pow_pos (hp p (by simp)))
        (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem enumerate_complete {ps es : List Nat} {budget maxExponent : Nat}
    (hp : ∀ p ∈ ps, 0 < p) (he : ∀ e ∈ es, 0 < e)
    (hnonempty : es ≠ []) (hlen : es.length ≤ ps.length)
    (hsorted : es.Pairwise (· ≥ ·)) (hmax : ∀ e ∈ es, e ≤ maxExponent)
    (hbudget : poweredProduct ps es ≤ budget) : es ∈ enumerate ps budget maxExponent := by
  induction ps generalizing es budget maxExponent with
  | nil => exact (hnonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))).elim
  | cons p ps ih =>
    cases es with
    | nil => exact (hnonempty rfl).elim
    | cons e es =>
      have hepos : 0 < e := he e (by simp)
      have hemax : e ≤ maxExponent := hmax e (by simp)
      have hp' : ∀ q ∈ ps, 0 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hpower_pos : 0 < p ^ e := Nat.pow_pos (hp p (by simp))
      have hproduct_pos : 0 < poweredProduct ps es := poweredProduct_pos hp'
      change p ^ e * poweredProduct ps es ≤ budget at hbudget
      have hpower_le : p ^ e ≤ budget :=
        Nat.le_trans (Nat.le_mul_of_pos_right _ hproduct_pos) hbudget
      have htail_budget : poweredProduct ps es ≤ budget / p ^ e := by
        apply (Nat.le_div_iff_mul_le hpower_pos).2
        simpa [Nat.mul_comm] using hbudget
      simp only [enumerate, List.mem_flatMap, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
      refine ⟨e, ⟨⟨by omega, by omega⟩, hpower_le⟩, ?_⟩
      by_cases hempty : es = []
      · subst es
        simp
      · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨es, ?_, rfl⟩)
        exact ih hp' (fun n hn => he n (List.mem_cons_of_mem _ hn)) hempty
          (Nat.le_of_succ_le_succ hlen) (List.pairwise_cons.mp hsorted).2
          (List.pairwise_cons.mp hsorted).1 htail_budget

theorem poweredProduct_ge_prod {ps es : List Nat} (hlen : ps.length ≤ es.length)
    (hp : ∀ p ∈ ps, 0 < p) (he : ∀ e ∈ es, 0 < e) :
    ps.prod ≤ poweredProduct ps es := by
  induction ps generalizing es with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hpow : p ≤ p ^ e := by
        have h := Nat.pow_le_pow_right (hp p (by simp)) (show 1 ≤ e from he e (by simp))
        simpa using h
      have htail := ih (Nat.le_of_succ_le_succ hlen)
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (fun d hd => he d (List.mem_cons_of_mem _ hd))
      exact Nat.mul_le_mul hpow htail

theorem mem_shapes_of_fits {es : List Nat} (he : ∀ e ∈ es, 0 < e)
    (hnonempty : es ≠ []) (hsorted : es.Pairwise (· ≥ ·))
    (hbudget : compressed es ≤ limit) : es ∈ shapes := by
  have hp : ∀ p ∈ primes, 0 < p := by simp [primes]
  have hlen : es.length ≤ 9 := by
    by_cases h : es.length ≤ 9
    · exact h
    · have h9 : primes.length ≤ es.length := by change 9 ≤ es.length; omega
      have hprod := poweredProduct_ge_prod h9 hp he
      have hfalse : 223092870 ≤ limit := Nat.le_trans hprod hbudget
      exact ((by decide : ¬ 223092870 ≤ limit) hfalse).elim
  have hmax : ∀ e ∈ es, e ≤ 26 := by
    cases es with
    | nil => simp
    | cons e es =>
      have hhead : e ≤ 26 := by
        by_cases h : e ≤ 26
        · exact h
        · have hpow : 2 ^ 27 ≤ 2 ^ e := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          have hrest : 0 < poweredProduct [3, 5, 7, 11, 13, 17, 19, 23] es :=
            poweredProduct_pos (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
          have hterm : 2 ^ e ≤ compressed (e :: es) :=
            Nat.le_mul_of_pos_right _ hrest
          exact ((by decide : ¬ 2 ^ 27 ≤ limit) (Nat.le_trans hpow (Nat.le_trans hterm hbudget))).elim
      intro d hd
      rcases List.mem_cons.mp hd with h | h
      · exact h ▸ hhead
      · exact Nat.le_trans ((List.pairwise_cons.mp hsorted).1 d h) hhead
  exact enumerate_complete hp he hnonempty hlen hsorted hmax hbudget

def checked (known : Nat → Nat) (es : List Nat) : Bool :=
  recurrence known es == es.sum * known (compressed es)

end A402837Finite
