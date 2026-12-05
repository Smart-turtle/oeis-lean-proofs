import A402837Bounds

namespace A402837

open A402837Bounds A402837Source

/-- The squarefree kernel is the product of the distinct prime divisors. -/
def squarefreeKernel (n : ℕ) : ℕ := n.primeFactors.prod id

noncomputable def orderedPrimePrefix (k : ℕ) : List ℕ :=
  List.ofFn fun i : Fin k => Nat.nth Nat.Prime i.val

/-- The product of exactly the first k primes, with an empty zeroth product. -/
noncomputable def indexedPrimorial (k : ℕ) : ℕ := (orderedPrimePrefix k).prod

private theorem bases_prod (n : ℕ) : (bases n).prod = squarefreeKernel n := by
  unfold squarefreeKernel bases
  simpa using
    (List.prod_toFinset (fun p : ℕ => p) (n.primeFactors.sort_nodup (· ≤ ·))).symm

private theorem prefix_prime (k : ℕ) : ∀ p ∈ orderedPrimePrefix k, p.Prime := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem prefix_sorted (k : ℕ) : (orderedPrimePrefix k).Pairwise (· ≤ ·) := by
  unfold orderedPrimePrefix
  exact (show Monotone (fun i : Fin k => Nat.nth Nat.Prime i.val) from
    fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h).sortedLE_ofFn.pairwise

/-- The predicate used for A080259 is equivalent to saying that the squarefree
kernel is not any indexed primorial. -/
theorem skips_iff_kernel_not_primorial (n : ℕ) :
    skips n ↔ ¬ ∃ k, squarefreeKernel n = indexedPrimorial k := by
  classical
  have h : ¬ skips n ↔ ∃ k, squarefreeKernel n = indexedPrimorial k := by
    constructor
    · intro hn
      let k := (bases n).length
      have heq : bases n = orderedPrimePrefix k := by
        apply List.ext_getElem
        · simp [orderedPrimePrefix, k]
        · intro i hi _
          have he : (bases n)[i] = Nat.nth Nat.Prime i :=
            Classical.byContradiction (fun he => hn ⟨⟨i, hi⟩, he⟩)
          simpa [orderedPrimePrefix] using he
      exact ⟨k, (bases_prod n).symm.trans (congrArg List.prod heq)⟩
    · rintro ⟨k, hEq⟩ ⟨i, hi⟩
      have hproducts : (bases n).prod = (orderedPrimePrefix k).prod :=
        (bases_prod n).trans hEq
      have hpb : ∀ p ∈ bases n, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
      have hperm := (Nat.primeFactorsList_unique hproducts hpb).trans
        (Nat.primeFactorsList_unique rfl (prefix_prime k)).symm
      have hbSorted : (bases n).Pairwise (· ≤ ·) :=
        n.primeFactors.sortedLT_sort.pairwise.imp (fun h => h.le)
      have hl := hperm.eq_of_pairwise' hbSorted (prefix_sorted k)
      have he : (bases n)[i.val] = Nat.nth Nat.Prime i.val := by
        simpa [hl, orderedPrimePrefix]
      exact hi he
  exact Classical.not_not.symm.trans (not_congr h)

#print axioms skips_iff_kernel_not_primorial

end A402837
