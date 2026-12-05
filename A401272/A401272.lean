import A401272Plans

set_option maxHeartbeats 0
set_option maxRecDepth 35000

namespace A401272

theorem prefix_sums : (abundantPrefix 238).sum = 117971 ∧ (abundantPrefix 239).sum = 118943 ∧
    (abundantPrefix 240).sum = 119921 ∧ (evenPrefix 239).sum = 118976 := by
  decide +kernel

def winningList : List Nat := 990 :: (abundantPrefix 239).erase 968

theorem winning_data : 968 ∈ abundantPrefix 239 ∧ 990 ∉ abundantPrefix 239 ∧
    990 ∈ catalog ∧ winningList.sum = 118965 ∧ abundantB 118965 = true := by
  decide +kernel

theorem winning_admissible : Admissible 239 118965 := by
  obtain ⟨hremove, hnew, hin, hsum, hab⟩ := winning_data
  have hnodup := (prefix_sorted 239).imp Nat.ne_of_lt
  refine ⟨(abundantB_iff _).mp hab, winningList, ?_, ?_, hsum, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => hnew (List.erase_subset h), hnodup.erase _⟩
  · simp only [winningList, List.length_cons, List.length_erase_of_mem hremove,
      prefix_length (n := 239) (by decide)]
  · intro x hx
    rcases List.mem_cons.mp hx with e | h
    · exact e ▸ ((mem_catalog 990).mp hin).2
    · exact prefix_member_abundant (List.erase_subset h)

private theorem second_odd {xs : List Nat} (hnd : xs.Nodup) (h945 : 945 ∈ xs)
    (he : xs.sum % 2 = 0) : ∃ y ∈ xs, y ≠ 945 ∧ y % 2 = 1 := by
  by_contra h
  have all_even : ∀ y ∈ xs.erase 945, y % 2 = 0 := by
    intro y hy
    have hm := (hnd.mem_erase_iff.mp hy)
    by_cases hy0 : y % 2 = 0
    · exact hy0
    · exact (h ⟨y, hm.2, hm.1, by omega⟩).elim
  have hrest := sum_even_of_even _ all_even
  have hsum := (List.perm_cons_erase h945).sum_eq
  simp only [List.sum_cons] at hsum
  omega

theorem last_window_safe : safeWindow 118943 118965 = true := by
  decide +kernel

theorem term_239_lower {total : Nat} (ha : Admissible 239 total) : 118965 ≤ total := by
  obtain ⟨hab, xs, hnd, hlen, hsum, hq⟩ := ha
  have hbase := prefix_lower hnd (n := 239) (by omega) hq
  rw [prefix_sums.2.1, hsum] at hbase
  by_contra hlow
  have hlt : total < 118965 := by omega
  by_cases hodd : total % 2 = 1
  · exact safeWindow_spec last_window_safe hbase hlt hodd hab
  · by_cases h945 : 945 ∈ xs
    · obtain ⟨y, hy, hyne, hyodd⟩ := second_odd hnd h945 (by omega)
      have hyLarge := other_odd_abundant_ge (hq y hy) hyodd hyne
      have hrem := prefix_lower (hnd.erase y) (n := 238)
        (by rw [List.length_erase_of_mem hy, hlen])
        (fun z hz => hq z (List.erase_subset hz))
      rw [prefix_sums.1] at hrem
      have hsplit := (List.perm_cons_erase hy).sum_eq
      simp only [List.sum_cons, hsum] at hsplit
      omega
    · have he := evenPrefix_lower hnd (n := 239) (by omega) hq h945
      rw [prefix_sums.2.2.2, hsum] at he
      omega

theorem term_239 : IsTerm 239 118965 :=
  ⟨winning_admissible, fun _ => term_239_lower⟩

theorem early_term_even {n total : Nat} (hn : 1 ≤ n) (hcut : n < 239)
    (ht : IsTerm n total) : total % 2 = 0 := by
  obtain ⟨plan, hnPlan, hcheck⟩ := early_even_witness n hn hcut
  subst n
  obtain ⟨hAdm, hEven, hSafe⟩ := checkPlan_spec plan hn (by omega) hcheck
  obtain ⟨hAb, xs, hnd, hlen, hsum, hq⟩ := ht.1
  have lower := prefix_lower hnd (n := plan.n) (by omega) hq
  rw [hsum] at lower
  have upper := ht.2 _ hAdm
  by_cases hEq : total = (witnessList plan).sum
  · simpa only [hEq] using hEven
  · by_contra hnEven
    exact safeWindow_spec hSafe lower (by omega) (by omega) hAb

theorem least_odd_term : IsLeast {total : Nat | Odd total ∧ ∃ n, 1 ≤ n ∧ IsTerm n total} 118965 := by
  constructor
  · exact ⟨⟨59482, by decide⟩, ⟨239, by decide, term_239⟩⟩
  · intro total hm
    obtain ⟨ho, n, hn, ht⟩ := hm
    have hodd : total % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    by_cases hcut : n < 239
    · have hEven := early_term_even hn hcut ht
      omega
    · by_cases h239 : n = 239
      · subst n
        exact term_239_lower ht.1
      · obtain ⟨_, xs, hnd, hlen, hsum, hq⟩ := ht.1
        have h := prefix_lower hnd (n := 240) (by omega) hq
        rw [prefix_sums.2.2.1, hsum] at h
        omega

#print axioms term_239
#print axioms least_odd_term

end A401272
