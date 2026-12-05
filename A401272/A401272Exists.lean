import A401272Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace A401272

private theorem abundant_multiple_twelve (k : Nat) (hk : 0 < k) : Abundant (k*12) := by
  let s := (12 : ℕ).divisors.image (fun d => k*d)
  have hs : s ⊆ (k*12).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    apply Nat.mem_divisors.mpr
    exact ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd), Nat.ne_of_gt (Nat.mul_pos hk (by decide))⟩
  have hsum : ∑ x ∈ s, x = k*28 := by
    unfold s
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hk hab),← Finset.mul_sum]
    congr 1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; omega : ∀ i ∈ (k*12).divisors, i ∉ s → 0 ≤ i)
  rw [hsum] at hle
  unfold Abundant
  omega

private def twelveList (n : Nat) := (List.range n).map (fun i => (i+1)*12)

theorem exists_abundant_sum (n : Nat) (hn : 0<n) :
    ∃ xs : List Nat, xs.length=n ∧ xs.Nodup ∧ (∀ x ∈ xs, Abundant x) ∧ Abundant xs.sum := by
  refine ⟨twelveList n, by simp [twelveList], ?_, ?_, ?_⟩
  · exact List.nodup_range.map (fun a b (h : (a+1)*12=(b+1)*12) => by omega)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact abundant_multiple_twelve (i+1) (by omega)
  · let ys := (List.range n).map (fun i => i+1)
    have hm (l : List Nat) : (l.map (fun k => k*12)).sum = l.sum*12 := by
      induction l with
      | nil => rfl
      | cons y l ih => simp [ih, Nat.add_mul]
    have he : (twelveList n).sum = ys.sum*12 := by
      rw [← hm]; simp [twelveList,ys,List.map_map,Function.comp_def]
    have pos : 0<ys.sum := by
      have hh : 1 ∈ ys := List.mem_map.mpr ⟨0,List.mem_range.mpr hn,rfl⟩
      exact List.single_le_sum (fun a _ => Nat.zero_le a) _ hh
    exact he ▸ abundant_multiple_twelve _ pos

#print axioms exists_abundant_sum
end A401272

