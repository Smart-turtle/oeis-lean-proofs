import A402837Mathematics

namespace A402837
/-- Unordered products with at least two integer factors, all strictly greater than one. -/
abbrev ProperFactors (n : Nat) := {s : Factors n // 2 ≤ s.val.card}

theorem proper_count (n : Nat) (hn : 0<n) :
    Nat.card (ProperFactors n) = Nat.card (Factors n) - 1 := by
  classical
  let base : Multiset Nat := if n=1 then 0 else {n}
  have hbprod : base.prod=n := by by_cases h : n=1 <;> simp [base,h]
  have hbcard : base.card < 2 := by by_cases h : n=1 <;> simp [base,h]
  have hbmem : ∀ d∈base, 1<d := by
    intro d hd
    by_cases h : n=1
    · simp [base,h] at hd
    · have : d=n := by simpa [base,h] using hd
      omega
  let triv : {s : Factors n // ¬ 2 ≤ s.val.card} := ⟨⟨base,hbmem,hbprod⟩,by change ¬2 ≤ base.card; omega⟩
  have hc : Nat.card {s : Factors n // ¬ 2 ≤ s.val.card} = 1 := by
    suffices h : ∀ u, u = triv from Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (h a).trans (h b).symm⟩, ⟨triv⟩⟩
    intro u
    apply Subtype.ext
    apply Subtype.ext
    change u.val.val=base
    have hp := u.val.property.2
    have hlen := u.property
    rcases Nat.eq_zero_or_pos u.val.val.card with h0 | h1
    · have he := Multiset.card_eq_zero.mp h0
      have he1 : n=1 := by simpa [he] using hp.symm
      simp [he,base,he1]
    · obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show u.val.val.card=1 by omega)
      have hv : a=n := by simpa [ha] using hp
      have hbig := u.val.property.1 a (by simp [ha])
      simp [ha,base,show n≠1 by omega,hv]
  have hw := Nat.card_congr (Equiv.sumCompl (fun s : Factors n => 2 ≤ s.val.card))
  rw [Nat.card_sum, hc] at hw
  change Nat.card (ProperFactors n) + 1 = Nat.card (Factors n) at hw
  omega

#print axioms proper_count
end A402837

