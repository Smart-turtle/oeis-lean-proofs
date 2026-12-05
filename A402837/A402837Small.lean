import A402837Budget
import Mathlib.Data.List.Dedup
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace A402837Bounds
open A402837Source A402837Order
def Checked (n : Nat) (xs : List Nat) : Prop :=
  xs.prod = n ∧ (∀ p ∈ xs, Nat.Prime p) ∧ xs.Pairwise (· ≤ ·)
instance (n : Nat) (xs : List Nat) : Decidable (Checked n xs) := by unfold Checked; infer_instance
def rawShape (xs : List Nat) := (xs.dedup.map xs.count).foldr insertExp []
theorem checked_spec {n : Nat} {xs : List Nat} (h : Checked n xs) :
    shape n = rawShape xs ∧ bases n = xs.dedup := by
  have he := (Nat.primeFactorsList_unique h.1 h.2.1).eq_of_pairwise' h.2.2 (Nat.primeFactorsList_sorted _).pairwise
  have hfe : n.primeFactors = xs.dedup.toFinset := by ext p; simp [← Nat.toFinset_factors, ← he]
  have hb : bases n = xs.dedup := by
    unfold bases
    rw [hfe]
    exact (List.toFinset_sort _ xs.nodup_dedup).mpr (h.2.2.sublist xs.dedup_sublist)
  refine ⟨?_,hb⟩
  simp only [shape,exponents,hb,rawShape,← Nat.primeFactorsList_count_eq,← he]


theorem exception_excluded (n : Nat) (hlo : 4032<n) (hhi : n<4320) : shape n ≠ [6,2,1] := by
  intro he
  have h6 : 6 ∈ exponents n := (sort_perm _).mem_iff.mp (show 6 ∈ shape n by rw [he]; simp)
  obtain ⟨p,hp,hex⟩ := List.mem_map.mp h6
  have hpr := (source_representation n (by omega)).2.2.1 p hp
  have hd : p^6 ∣ n := by
    have h : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    simpa only [hex] using h
  have hp5 : p<5 := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left hh 6
    have hn := Nat.le_of_dvd (show 0<n by omega) hd
    norm_num at hpow
    omega
  have h2 := hpr.two_le
  have hp4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hpr
  have hcases : 64 ∣ n ∨ 729 ∣ n := by
    rcases (show p=2 ∨ p=3 by omega) with rfl | rfl
    · exact Or.inl hd
    · exact Or.inr hd
  have hvalues : n=4096 ∨ n=4160 ∨ n=4224 ∨ n=4288 := by omega
  rcases hvalues with rfl | rfl | rfl | rfl
  · have h := (checked_spec (by decide +kernel : Checked 4096 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])).1
    exact (by decide : rawShape [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] ≠ [6,2,1]) (h.symm.trans he)
  · have h := (checked_spec (by decide +kernel : Checked 4160 [2, 2, 2, 2, 2, 2, 5, 13])).1
    exact (by decide : rawShape [2, 2, 2, 2, 2, 2, 5, 13] ≠ [6,2,1]) (h.symm.trans he)
  · have h := (checked_spec (by decide +kernel : Checked 4224 [2, 2, 2, 2, 2, 2, 2, 3, 11])).1
    exact (by decide : rawShape [2, 2, 2, 2, 2, 2, 2, 3, 11] ≠ [6,2,1]) (h.symm.trans he)
  · have h := (checked_spec (by decide +kernel : Checked 4288 [2, 2, 2, 2, 2, 2, 67])).1
    exact (by decide : rawShape [2, 2, 2, 2, 2, 2, 67] ≠ [6,2,1]) (h.symm.trans he)
theorem endpoint_70761600 : shape 70761600 = [7, 5, 2, 1, 1] ∧ bases 70761600 = [2, 3, 5, 7, 13] := by
  have h : Checked 70761600 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 13] := by decide +kernel
  exact (checked_spec h).imp (fun he => he.trans (by decide)) (fun he => he.trans (by decide))
theorem endpoint_59875200 : shape 59875200 = [7, 5, 2, 1, 1] ∧ bases 59875200 = [2, 3, 5, 7, 11] := by
  have h : Checked 59875200 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11] := by decide +kernel
  exact (checked_spec h).imp (fun he => he.trans (by decide)) (fun he => he.trans (by decide))
theorem endpoint_2880 : shape 2880 = [6, 2, 1] ∧ bases 2880 = [2, 3, 5] := by
  have h : Checked 2880 [2, 2, 2, 2, 2, 2, 3, 3, 5] := by decide +kernel
  exact (checked_spec h).imp (fun he => he.trans (by decide)) (fun he => he.trans (by decide))
theorem endpoint_4320 : shape 4320 = [5, 3, 1] ∧ bases 4320 = [2, 3, 5] := by
  have h : Checked 4320 [2, 2, 2, 2, 2, 3, 3, 3, 5] := by decide +kernel
  exact (checked_spec h).imp (fun he => he.trans (by decide)) (fun he => he.trans (by decide))

#print axioms exception_excluded
#print axioms endpoint_70761600
end A402837Bounds

