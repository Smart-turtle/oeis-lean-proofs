import A402837ListGlue
import A402837PositiveShape
import A402837Budget

namespace A402837

open A402837Finite

private theorem sum_sub_plus (es us : List ℕ) (h : List.Forall₂ (· ≤ ·) us es) :
    (es.zipWith (· - ·) us).sum + us.sum = es.sum := by
  induction h with
  | nil => rfl
  | cons hrel htail ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons]
    omega

private theorem sum_pos_of_member {us : List ℕ} {u : ℕ} (hm : u ∈ us) (hp : 0 < u) :
    0 < us.sum := by
  induction us with
  | nil => simp at hm
  | cons a us ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp; omega
    · simp only [List.sum_cons]
      have := ih hm
      omega

private theorem sub_budget (ps es us : List ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (h : List.Forall₂ (· ≤ ·) us es) :
    poweredProduct ps (es.zipWith (· - ·) us) ≤ poweredProduct ps es := by
  induction h generalizing ps with
  | nil => rfl
  | @cons u e us es hrel htail ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [List.zipWith_cons_cons, poweredProduct]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (hp p (by simp)) (Nat.sub_le _ _))
        (ih ps (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

private theorem count_at_one : Nat.card (Factors 1) = 1 := by
  classical
  let a : Factors 1 := ⟨0, by simp⟩
  have h (s : Factors 1) : s = a := by
    apply Subtype.ext
    change s.val = 0
    by_contra hne
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have hle : ({d} : Multiset ℕ) ≤ s.val := Multiset.singleton_le.mpr hd
    have hdiv := Multiset.prod_dvd_prod_of_le hle
    rw [Multiset.prod_singleton, s.property.2] at hdiv
    have : d = 1 := Nat.dvd_one.mp hdiv
    have := s.property.1 d hd
    omega
  let : Unique (Factors 1) := ⟨⟨a⟩, h⟩
  exact Nat.card_unique

private theorem countAtList_eq_key {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (us : List ℕ) (h : us.length = k) (hlen : us.length ≤ primes.length) :
    countAtList p us = Nat.card (Factors (key us)) := by
  subst k
  rw [countAtList_eq_get]
  exact (count_key_eq us p hp hinj hlen).symm

/-- The implementation's canonical residual lookups match the real recurrence. -/
theorem recurrence_on_keys (es : List ℕ) (hlen : es.length ≤ primes.length) :
    es.sum * Nat.card (Factors (compressed es)) =
      listRecurrence (fun us => Nat.card (Factors (key us))) es := by
  let p := listPrime primes es hlen
  have hp : ∀ i, (p i).Prime := listPrime_prime es hlen
  have hinj : Function.Injective p := listPrime_injective es hlen
  have heq : countAtList p es = Nat.card (Factors (compressed es)) := by
    rw [countAtList_eq_get]
    exact congrArg (fun n => Nat.card (Factors n)) (poweredProduct_eq_get primes es hlen).symm
  rw [← heq, recurrence_on_lists es p hp hinj]
  apply listRecurrence_congr
  intro u hu _
  have hrel := mem_enumerateSubvectors.mp hu
  have hl : (es.zipWith (· - ·) u).length = es.length := by
    simp [List.length_zipWith, hrel.length_eq]
  exact countAtList_eq_key p hp hinj _ hl (hl.trans_le hlen)

/-- A table that passes the local recurrence checks at all fitting shapes
contains the actual multiplicative partition counts at those shapes. -/
theorem checked_table_correct (K : ℕ → ℕ) (hbase : K 1 = 1)
    (hcheck : ∀ es : List ℕ, (∀ e ∈ es, 0 < e) → es ≠ [] →
      es.Pairwise (· ≥ ·) → compressed es ≤ limit → checked K es = true) :
    ∀ es : List ℕ, (∀ e ∈ es, 0 < e) → es.Pairwise (· ≥ ·) →
      compressed es ≤ limit → es.length ≤ primes.length →
      K (compressed es) = Nat.card (Factors (compressed es)) := by
  have aux (w : ℕ) (es : List ℕ) (heq : es.sum = w)
      (hpos : ∀ e ∈ es, 0 < e) (hsorted : es.Pairwise (· ≥ ·))
      (hbudget : compressed es ≤ limit) (hlen : es.length ≤ primes.length) :
      K (compressed es) = Nat.card (Factors (compressed es)) := by
    induction w using Nat.strongRecOn generalizing es with
    | ind w ih =>
      by_cases he : es = []
      · subst es
        exact hbase.trans count_at_one.symm
      have hw : 0 < es.sum := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil es he
        exact sum_pos_of_member hx (hpos x hx)
      have ht (u : List ℕ) (hu : u ∈ enumerateSubvectors es) (hc : listContribution u ≠ 0) :
          K (key (es.zipWith (· - ·) u)) = Nat.card (Factors (key (es.zipWith (· - ·) u))) := by
        let v := es.zipWith (· - ·) u
        have hrel := mem_enumerateSubvectors.mp hu
        have hvlen : v.length = es.length := by simp [v, List.length_zipWith, hrel.length_eq]
        have hvl : v.length ≤ primes.length := hvlen.trans_le hlen
        have hvlt : (normalize v).sum < w := by
          obtain ⟨x, hx, hp⟩ := contribution_nonzero_implies_nonzero_subvector u hc
          have hu' := sum_pos_of_member hx hp
          have hadd : v.sum + u.sum = es.sum := sum_sub_plus es u hrel
          rw [normalize_sum]
          omega
        have hvbudget : compressed v ≤ limit := by
          have hp : ∀ p ∈ primes, 0 < p := by decide
          exact (sub_budget primes es u hp hrel).trans hbudget
        have hkeyb : key v ≤ limit :=
          (A402837Bounds.key_le_compressed v hvl).trans hvbudget
        exact ih (normalize v).sum hvlt (normalize v) rfl (normalize_positive v)
          (normalize_sorted v) hkeyb ((normalize_length_le v).trans hvl)
      have heq' := hcheck es hpos he hsorted hbudget
      have hchecked : recurrence K es = es.sum * K (compressed es) :=
        beq_iff_eq.mp (by simpa only [checked] using heq')
      have hr := hchecked.symm.trans (recurrence_implementation_agrees K es)
      have hcongr := listRecurrence_congr (fun us => K (key us))
        (fun us => Nat.card (Factors (key us))) es ht
      exact Nat.eq_of_mul_eq_mul_left hw
        ((hr.trans hcongr).trans (recurrence_on_keys es hlen).symm)
  intro es
  exact aux es.sum es rfl

#print axioms recurrence_on_keys
#print axioms checked_table_correct

end A402837
