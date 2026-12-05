import A402837Final
import A402837Proper
import A402837Primorial

namespace A402837

/-- Positive weak records under the cardinality of the proper factorizations
whose squarefree kernel is not the product of the first k primes for any k. -/
def intersectionAfter4032 : Set Nat := {n |
  4032 < n ∧
  (∀ m, 0 < m → m < n → Nat.card (ProperFactors m) ≤ Nat.card (ProperFactors n)) ∧
  ¬ ∃ k, squarefreeKernel n = indexedPrimorial k}

/-- The answer to Michael De Vlieger's question in the A402837 entry. -/
theorem next_intersection : IsLeast intersectionAfter4032 70761600 := by
  have hset : intersectionAfter4032 = CommonAfter4032 := by
    ext n
    change (4032<n ∧ _ ∧ _) ↔ (4032<n ∧ WeakRecord n ∧ A402837Bounds.skips n)
    constructor
    · rintro ⟨hn,hrec,hk⟩
      refine ⟨hn, ⟨by omega, fun m hm hmn => ?_⟩, (skips_iff_kernel_not_primorial _).mpr hk⟩
      simpa only [proper_count _ hm, proper_count _ (by omega : 0<n), properFactorCount, factorCount]
        using hrec m hm hmn
    · rintro ⟨hn,hrec,hk⟩
      refine ⟨hn, fun m hm hmn => ?_, (skips_iff_kernel_not_primorial _).mp hk⟩
      simpa only [proper_count _ hm, proper_count _ (by omega : 0<n), properFactorCount, factorCount]
        using hrec.2 m hm hmn
  rw [hset]
  exact next_common_term

theorem count_at_next_intersection : Nat.card (ProperFactors 70761600) = 525029 :=
  (proper_count _ (by decide)).trans proper_factorization_count

#print axioms next_intersection
#print axioms count_at_next_intersection
end A402837
