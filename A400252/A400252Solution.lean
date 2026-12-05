import A400252Source
import A400252

namespace A400252

/-- Strict record positions of the 2-adic valuation of the defining OEIS product. -/
theorem original_record_positions (n : Nat) :
    (0 < n ∧ ∀ m, 0 < m → m < n → A400252Source.original m < A400252Source.original n) ↔
      ((∃ k, n = 2 ^ k) ∨ (∃ k, n = 3 ^ k)) ∧ n ≠ 3 ∧ n ≠ 9 := by
  rw [← record_iff, Record]
  have h (j : Nat) (hj : 0 < j) : A400252Source.original j = value j :=
    A400252Source.closed hj.ne'
  constructor
  · rintro ⟨hn,hs⟩
    exact ⟨hn,fun m hm hmn => by simpa [h m hm,h n hn] using hs m hm hmn⟩
  · rintro ⟨hn,hs⟩
    exact ⟨hn,fun m hm hmn => by simpa [h m hm,h n hn] using hs m hm hmn⟩

#print axioms original_record_positions

end A400252
