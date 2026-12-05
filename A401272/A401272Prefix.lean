import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace A401272

private theorem sorted_sum_lower_bound {ps xs : List ℕ}
    (hp : ps.Pairwise (· < ·)) (hx : xs.Pairwise (· < ·))
    (hlen : ps.length ≤ xs.length)
    (hcover : ∀ x ∈ xs, x ∈ ps ∨ ∀ p ∈ ps, p ≤ x) :
    ps.sum ≤ xs.sum := by
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [List.pairwise_cons] at hp hx
      have hpx : p ≤ x := by
        rcases hcover x (by simp) with hxmem | hxall
        · rcases List.mem_cons.mp hxmem with hxhead | hxtail
          · exact hxhead ▸ Nat.le_refl p
          · exact (hp.1 x hxtail).le
        · exact hxall p (by simp)
      have hcoverTail : ∀ y ∈ xs, y ∈ ps ∨ ∀ q ∈ ps, q ≤ y := by
        intro y hy
        rcases hcover y (List.mem_cons_of_mem _ hy) with hymem | hyall
        · rcases List.mem_cons.mp hymem with hyhead | hytail
          · subst y
            exact ((hx.1 p hy).not_ge hpx).elim
          · exact Or.inl hytail
        · exact Or.inr (fun q hq => hyall q (List.mem_cons_of_mem _ hq))
      exact Nat.add_le_add hpx (ih hp.2 hx.2 (Nat.le_of_succ_le_succ hlen) hcoverTail)

/-- An increasing prefix whose omitted elements are all larger minimizes the sum. -/
theorem prefix_sum_lower_bound {ps xs : List ℕ}
    (hp : ps.Pairwise (· < ·)) (hx : xs.Nodup)
    (hlen : ps.length ≤ xs.length)
    (hcover : ∀ x ∈ xs, x ∈ ps ∨ ∀ p ∈ ps, p ≤ x) :
    ps.sum ≤ xs.sum := by
  let sorted := xs.mergeSort (fun a b => a ≤ b)
  have hperm : sorted.Perm xs := List.mergeSort_perm _ _
  have hnodes : sorted.Nodup := hperm.nodup_iff.mpr hx
  have hsorted : sorted.SortedLE := List.sortedLE_mergeSort
  have hweak : sorted.Pairwise (· ≤ ·) := hsorted.pairwise
  have hstrict : sorted.Pairwise (· < ·) := by
    exact (hweak.and hnodes).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlen' : ps.length ≤ sorted.length := by simpa [hperm.length_eq] using hlen
  rw [← hperm.sum_eq]
  exact sorted_sum_lower_bound hp hstrict hlen' (fun x hx => hcover x (hperm.mem_iff.mp hx))

theorem take_cover_of_ordered {l : List ℕ} (horder : l.Pairwise (· < ·)) {n x : ℕ}
    (hx : x ∈ l) : x ∈ l.take n ∨ ∀ y ∈ l.take n, y ≤ x := by
  by_cases htake : x ∈ l.take n
  · exact Or.inl htake
  · right
    have hdrop : x ∈ l.drop n := by
      have hm : x ∈ l.take n ++ l.drop n := by simpa only [List.take_append_drop] using hx
      have h := List.mem_append.mp hm
      exact h.resolve_left htake
    have ho : (l.take n ++ l.drop n).Pairwise (· < ·) := by
      simpa only [List.take_append_drop] using horder
    have hcross := (List.pairwise_append.mp ho).2.2
    exact fun y hy => (hcross y hy x hdrop).le

end A401272
