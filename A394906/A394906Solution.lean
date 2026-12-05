import A394906

namespace A394906

/-- At each OEIS index a largest representation exists, and every such word
has the stated digit bounds (positions zero and one have weights 2 and 3). -/
theorem digit_conjecture (n : Nat) (hn : 2 ≤ n) :
    (∃ d, Optimal n d) ∧
      ∀ d, Optimal n d → d 0 ≤ 2 ∧ d 1 ≤ 2 ∧ ∀ i, 2 ≤ i → d i ≤ 1 :=
  ⟨optimal_exists n hn, fun _ h => decimal_digit_bound h⟩

#print axioms digit_conjecture

end A394906
