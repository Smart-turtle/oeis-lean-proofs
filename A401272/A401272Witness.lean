import A401272CatalogData

set_option maxHeartbeats 0
set_option maxRecDepth 35000

namespace A401272

def abundantB (n : Nat) : Bool := decide (2 * n < fastSigma n)

theorem abundantB_iff (n : Nat) : abundantB n = true ↔ Abundant n := by
  simp only [abundantB, decide_eq_true_eq, abundant_iff]

theorem catalog_eq : catalog = (List.range 1001).filter abundantB := by
  decide +kernel

theorem mem_catalog (n : Nat) : n ∈ catalog ↔ n < 1001 ∧ Abundant n := by
  rw [catalog_eq, List.mem_filter, List.mem_range, abundantB_iff]

def evenCatalog : List Nat := catalog.filter fun n => n % 2 = 0

theorem mem_evenCatalog (n : Nat) : n ∈ evenCatalog ↔ n ∈ catalog ∧ n % 2 = 0 := by
  simp only [evenCatalog, List.mem_filter, decide_eq_true_eq]

theorem catalog_sorted : catalog.Pairwise (· < ·) := by
  rw [catalog_eq]
  exact List.pairwise_lt_range.filter _

theorem evenCatalog_sorted : evenCatalog.Pairwise (· < ·) :=
  catalog_sorted.filter _

theorem catalog_long : 240 ≤ catalog.length := by decide +kernel
theorem evenCatalog_long : 239 ≤ evenCatalog.length := by decide +kernel

def abundantPrefix (n : Nat) : List Nat := catalog.take n
def evenPrefix (n : Nat) : List Nat := evenCatalog.take n

theorem prefix_length {n : Nat} (hn : n ≤ 240) : (abundantPrefix n).length = n :=
  List.length_take_of_le (Nat.le_trans hn catalog_long)

theorem evenPrefix_length {n : Nat} (hn : n ≤ 239) : (evenPrefix n).length = n :=
  List.length_take_of_le (Nat.le_trans hn evenCatalog_long)

theorem prefix_member_abundant {n x : Nat} (hx : x ∈ abundantPrefix n) : Abundant x :=
  ((mem_catalog x).mp (List.mem_of_mem_take hx)).2

theorem evenPrefix_sorted (n : Nat) : (evenPrefix n).Pairwise (· < ·) :=
  evenCatalog_sorted.take

theorem prefix_sorted (n : Nat) : (abundantPrefix n).Pairwise (· < ·) :=
  catalog_sorted.take

theorem prefix_lower {n : Nat} {xs : List Nat} (hx : xs.Nodup) (hlen : n ≤ xs.length)
    (hq : ∀ x ∈ xs, Abundant x) : (abundantPrefix n).sum ≤ xs.sum := by
  apply prefix_sum_lower_bound (prefix_sorted n) hx ((List.length_take_le n catalog).trans hlen)
  intro x hmem
  by_cases hsmall : x < 1001
  · exact take_cover_of_ordered catalog_sorted ((mem_catalog x).mpr ⟨hsmall, hq x hmem⟩)
  · exact Or.inr fun p hp => by
      have hlt := ((mem_catalog p).mp (List.mem_of_mem_take hp)).1
      omega

private theorem catalog_odd : (catalog.filter fun n => n % 2 = 1) = [945] := by
  decide +kernel

theorem other_odd_abundant_ge {n : Nat} (hq : Abundant n) (ho : n % 2 = 1)
    (hne : n ≠ 945) : 1001 ≤ n := by
  by_cases hsmall : n < 1001
  · have hmem : n ∈ (catalog.filter fun n => n % 2 = 1) :=
      List.mem_filter.mpr ⟨(mem_catalog n).mpr ⟨hsmall, hq⟩, decide_eq_true ho⟩
    rw [catalog_odd, List.mem_singleton] at hmem
    exact (hne hmem).elim
  · omega

theorem evenPrefix_lower {n : Nat} {xs : List Nat} (hx : xs.Nodup)
    (hlen : n ≤ xs.length) (hq : ∀ x ∈ xs, Abundant x) (hno945 : 945 ∉ xs) :
    (evenPrefix n).sum ≤ xs.sum := by
  apply prefix_sum_lower_bound (evenPrefix_sorted n) hx
    ((List.length_take_le n evenCatalog).trans hlen)
  intro x hmem
  by_cases hsmall : x < 1001
  · have he : x % 2 = 0 := by
      by_cases he : x % 2 = 0
      · exact he
      · have hx' := other_odd_abundant_ge (hq x hmem) (by omega)
          (fun h => hno945 (h ▸ hmem))
        omega
    exact take_cover_of_ordered evenCatalog_sorted ((mem_evenCatalog x).mpr
      ⟨(mem_catalog x).mpr ⟨hsmall, hq x hmem⟩, he⟩)
  · exact Or.inr fun p hp => by
      have hpCat := ((mem_evenCatalog p).mp (List.mem_of_mem_take hp)).1
      have hlt := ((mem_catalog p).mp hpCat).1
      omega

def SumOfDistinctAbundants (n total : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ xs.length = n ∧ xs.sum = total ∧ ∀ x ∈ xs, Abundant x

def Admissible (n total : Nat) : Prop :=
  Abundant total ∧ SumOfDistinctAbundants n total

def IsTerm (n total : Nat) : Prop :=
  Admissible n total ∧ ∀ u, Admissible n u → total ≤ u

structure SwapPlan where
  n : Nat
  removed : Nat
  inserted : Nat

def witnessList (p : SwapPlan) : List Nat :=
  if p.inserted = 0 then evenPrefix p.n else
    p.inserted :: (evenPrefix p.n).erase p.removed

def swapOK (p : SwapPlan) : Bool :=
  if p.inserted = 0 then true else
    decide (p.removed ∈ evenPrefix p.n ∧ p.inserted ∉ evenPrefix p.n ∧ p.inserted ∈ evenCatalog)

def WindowEntry (x : Nat) : Bool := if x % 2 = 1 then !abundantB x else true

def safeWindow (lo hi : Nat) : Bool := (List.range' lo (hi - lo)).all WindowEntry

theorem safeWindow_spec {lo hi x : Nat} (h : safeWindow lo hi = true)
    (hlo : lo ≤ x) (hhi : x < hi) (hodd : x % 2 = 1) : ¬ Abundant x := by
  intro ha
  have hmem : x ∈ List.range' lo (hi - lo) := by rw [List.mem_range'_1]; omega
  have hx := List.all_eq_true.mp h x hmem
  simp [WindowEntry, hodd, (abundantB_iff x).mpr ha] at hx

def checkPlan (p : SwapPlan) : Bool :=
  let upper := (witnessList p).sum
  swapOK p && (abundantB upper && safeWindow (abundantPrefix p.n).sum upper)

theorem sum_even_of_even (xs : List Nat) (he : ∀ x ∈ xs, x % 2 = 0) :
    xs.sum % 2 = 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons, Nat.add_mod x xs.sum 2, he x (by simp),
      ih (fun y hy => he y (List.mem_cons_of_mem _ hy)), Nat.add_zero, Nat.zero_mod]

private theorem witnessList_spec (p : SwapPlan) (hn : 1 ≤ p.n) (hle : p.n ≤ 239)
    (hp : swapOK p = true) :
    (witnessList p).Nodup ∧ (witnessList p).length = p.n ∧
      (∀ x ∈ witnessList p, x ∈ evenCatalog) := by
  have hb := (evenPrefix_sorted p.n).imp Nat.ne_of_lt
  by_cases hzero : p.inserted = 0
  · simp only [witnessList, hzero, if_true]
    exact ⟨hb, evenPrefix_length hle, fun _ h => List.mem_of_mem_take h⟩
  · have hs : p.removed ∈ evenPrefix p.n ∧ p.inserted ∉ evenPrefix p.n ∧
        p.inserted ∈ evenCatalog := by simpa [swapOK, hzero] using hp
    simp only [witnessList, if_neg hzero]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hs.2.1 (List.erase_subset h), hb.erase _⟩, ?_, ?_⟩
    · rw [List.length_cons, List.length_erase_of_mem hs.1, evenPrefix_length hle]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hs.2.2
      · exact List.mem_of_mem_take (List.erase_subset h)

theorem checkPlan_spec (p : SwapPlan) (hn : 1 ≤ p.n) (hle : p.n ≤ 239)
    (hc : checkPlan p = true) :
    Admissible p.n (witnessList p).sum ∧ (witnessList p).sum % 2 = 0 ∧
      safeWindow (abundantPrefix p.n).sum (witnessList p).sum = true := by
  have hs : swapOK p = true ∧ abundantB (witnessList p).sum = true ∧
      safeWindow (abundantPrefix p.n).sum (witnessList p).sum = true := by
    simpa only [checkPlan, Bool.and_eq_true] using hc
  obtain ⟨hnd, hlen, hmem⟩ := witnessList_spec p hn hle hs.1
  refine ⟨⟨(abundantB_iff _).mp hs.2.1, ⟨witnessList p, hnd, hlen, rfl, ?_⟩⟩, ?_, hs.2.2⟩
  · intro x hx
    exact ((mem_catalog x).mp ((mem_evenCatalog x).mp (hmem x hx)).1).2
  · exact sum_even_of_even _ (fun x hx => ((mem_evenCatalog x).mp (hmem x hx)).2)

end A401272
