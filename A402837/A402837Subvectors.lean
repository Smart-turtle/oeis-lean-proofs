import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

namespace A402837

def enumerateSubvectors : List ℕ → List (List ℕ)
  | [] => [[]]
  | e :: es =>
    let tail := enumerateSubvectors es
    (List.range (e + 1)).flatMap fun d => tail.map (d :: ·)

theorem mem_enumerateSubvectors {es us : List ℕ} :
    us ∈ enumerateSubvectors es ↔ List.Forall₂ (· ≤ ·) us es := by
  induction es generalizing us with
  | nil => simp [enumerateSubvectors]
  | cons e es ih =>
    cases us with
    | nil => simp [enumerateSubvectors]
    | cons u us =>
      rw [List.forall₂_cons]
      simp only [enumerateSubvectors, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq]
      constructor
      · rintro ⟨d, hd, v, hv, rfl, rfl⟩
        exact ⟨by omega, ih.mp hv⟩
      · rintro ⟨hd, hu⟩
        exact ⟨u, by omega, us, ih.mpr hu, rfl, rfl⟩

theorem enumerateSubvectors_nodup (es : List ℕ) :
    (enumerateSubvectors es).Nodup := by
  induction es with
  | nil => simp [enumerateSubvectors]
  | cons e es ih =>
    rw [enumerateSubvectors, List.nodup_flatMap]
    refine ⟨fun d _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply List.nodup_range.imp
    intro a b hn
    apply List.disjoint_left.mpr
    intro z hz hm
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact hn (List.cons.inj hv).1.symm

def positiveCoordinate (sub : List ℕ) : ℕ := (sub.find? (0 < ·)).getD 0

/-- The contribution loop can stop at the first positive coordinate. Every
positive integer that divides all coordinates is at most that coordinate. -/
theorem divisors_bounded_by_first_coordinate (sub : List ℕ) (hne : ∃ u ∈ sub, 0 < u)
    (r : ℕ) (hr : ∀ u ∈ sub, r ∣ u) : r ≤ positiveCoordinate sub := by
  cases h : sub.find? (fun x => decide (0 < x)) with
  | none =>
    obtain ⟨u, hu, hpos⟩ := hne
    exact ((List.find?_eq_none.mp h) u hu (by simp [hpos])).elim
  | some u =>
    have hu : u ∈ sub := List.mem_of_find?_eq_some h
    have hpos : 0 < u :=
      of_decide_eq_true (List.find?_some (p := fun x : ℕ => decide (0 < x)) h)
    simpa [positiveCoordinate, h] using Nat.le_of_dvd hpos (hr u hu)

theorem contribution_loop_spec (sub : List ℕ) (hne : ∃ u ∈ sub, 0 < u) (r : ℕ) :
    r ∈ ((List.range' 1 (positiveCoordinate sub)).filter
      (fun d => sub.all (fun e => e % d == 0))) ↔ 0 < r ∧ ∀ e ∈ sub, r ∣ e := by
  simp only [List.mem_filter, List.mem_range'_1, List.all_eq_true, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨hmin, _⟩, hmod⟩
    exact ⟨hmin, hmod⟩
  · rintro ⟨hmin, hmod⟩
    have hmax := divisors_bounded_by_first_coordinate sub hne r
      (fun e he => Nat.dvd_iff_mod_eq_zero.mpr (hmod e he))
    exact ⟨⟨hmin, by omega⟩, hmod⟩

#print axioms mem_enumerateSubvectors
#print axioms enumerateSubvectors_nodup
#print axioms contribution_loop_spec

end A402837
