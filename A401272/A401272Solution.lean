import A401272
import A401272Exists

namespace A401272

private theorem admissible_exists (n : Nat) (hn : 0<n) : ∃ u, Admissible n u := by
  obtain ⟨xs,hlen,hnd,he,hs⟩ := exists_abundant_sum n hn
  exact ⟨xs.sum,hs,xs,hnd,hlen,rfl,he⟩

/-- The nth term, with 0 assigned to the unused index zero. -/
noncomputable def a (n : Nat) : Nat := by
  classical
  exact if hn : 0<n then Nat.find (admissible_exists n hn) else 0

theorem isTerm_a (n : Nat) (hn : 0<n) : IsTerm n (a n) := by
  classical
  unfold a
  rw [dif_pos hn]
  exact ⟨Nat.find_spec (admissible_exists n hn), fun u hu => Nat.find_min' _ hu⟩

theorem a_239 : a 239 = 118965 :=
  Nat.le_antisymm ((isTerm_a 239 (by decide)).2 _ term_239.1)
    (term_239.2 _ (isTerm_a 239 (by decide)).1)

/-- The least odd value of the full sequence, quantified over every positive index. -/
theorem smallest_odd_value : IsLeast {u : Nat | Odd u ∧ ∃ n : Nat, 0<n ∧ a n = u} 118965 := by
  refine ⟨⟨least_odd_term.1.1,239,by decide,a_239⟩, ?_⟩
  rintro u ⟨hodd,n,hn,rfl⟩
  exact least_odd_term.2 ⟨hodd,n,hn,isTerm_a n hn⟩

#print axioms a_239
#print axioms smallest_odd_value
end A401272
