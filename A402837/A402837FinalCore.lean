import A402837Meaning
import A402837TableProof
import Mathlib.Order.Bounds.Defs

namespace A402837

open A402837Bounds A402837Finite A402837Source A402837Order

/-- The number of unordered factorizations into factors greater than one,
including the one-factor decomposition for inputs greater than one. -/
noncomputable def factorCount (n : ℕ) : ℕ := Nat.card (Factors n)

/-- OEIS A028422, with one trivial factorization removed. -/
noncomputable def properFactorCount (n : ℕ) : ℕ := factorCount n - 1

/-- Weak records of the number of proper factorizations, as in OEIS A402837. -/
def WeakRecord (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → properFactorCount m ≤ properFactorCount n

/-- A080259 consists of the inputs omitting a prime in the initial prime prefix
of length equal to the number of distinct prime factors. -/
def CommonAfter4032 : Set ℕ := {n | 4032 < n ∧ WeakRecord n ∧ skips n}

private theorem factorCount_pos {n : ℕ} (hn : 0 < n) : 0 < factorCount n := by
  classical
  have h : Nonempty (Factors n) := by
    by_cases he : n = 1
    · subst n
      exact ⟨⟨0, by simp⟩⟩
    · refine ⟨⟨{n}, ?_⟩⟩
      constructor
      · intro d hd
        rw [Multiset.mem_singleton] at hd
        subst d
        omega
      · exact Multiset.prod_singleton n
  exact Nat.card_pos

theorem weakRecord_iff {n : ℕ} :
    WeakRecord n ↔ 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → factorCount m ≤ factorCount n := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun m hm hmn => ?_⟩
    have hle := h m hm hmn
    have hp := factorCount_pos hm
    have hq := factorCount_pos hn
    unfold properFactorCount at hle
    omega
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun m hm hmn => Nat.sub_le_sub_right (h m hm hmn) 1⟩

structure NumericCertificate (K : ℕ → ℕ) (prev : ℕ → List ℕ) : Prop where
  one : K 1 = 1
  count2880 : K 2880 = 289
  count4320 : K 4320 = 382
  count59875200 : K 59875200 = 525030
  previous : ∀ x, (prev x).Pairwise (· ≥ ·) ∧ (∀ e ∈ prev x, 0 < e) ∧
    (prev x).length ≤ primes.length
  checks : ∀ es : List ℕ, (∀ e ∈ es, 0 < e) → es ≠ [] →
    es.Pairwise (· ≥ ·) → compressed es ≤ limit →
    checked K es = true ∧ K (compressed es) ≤ 525030 ∧
      (defective es ≤ 4032 → K (compressed es) < K 2880 ∨ es = [6, 2, 1]) ∧
      (4032 < defective es → defective es < limit →
        compressed (prev (defective es)) < defective es ∧
          K (compressed es) < K (compressed (prev (defective es))))

structure SmallCertificates : Prop where
  exclusion : ∀ n : ℕ, 4032 < n → n < 4320 → shape n ≠ [6, 2, 1]
  shape2880 : shape 2880 = [6, 2, 1]
  shape4320 : shape 4320 = [5, 3, 1]
  shapeLimit : shape limit = [7, 5, 2, 1, 1]
  basesLimit : bases limit = [2, 3, 5, 7, 13]

private theorem exists_base_length (n : ℕ) (hn : 1 < n) :
    ∃ t : ℕ, (bases n).length = t + 1 := by
  cases he : (bases n).length with
  | zero =>
    have hb : bases n = [] := List.length_eq_zero_iff.mp he
    have hprod := (source_representation n (by omega)).1
    rw [hb] at hprod
    change 1 = n at hprod
    omega
  | succ t => exact ⟨t, rfl⟩

private theorem shape_constraints (n t : ℕ) (hn : 1 < n) (hl : (bases n).length = t + 1)
    (hB : n ≤ limit) :
    (shape n).Pairwise (· ≥ ·) ∧ (∀ e ∈ shape n, 0 < e) ∧ shape n ≠ [] ∧
      (shape n).length ≤ primes.length ∧ compressed (shape n) ≤ limit := by
  have h := shape_properties n (by omega)
  have hlen : (shape n).length = t + 1 := h.2.2.trans hl
  have ht := length_bound n t (by omega) hl hB
  refine ⟨h.1, h.2.1, ?_, ?_, (compressed_shape n t (by omega) hl).trans hB⟩
  · intro hnil
    simp [hnil] at hlen
  · change (shape n).length ≤ 9
    omega

private theorem table_lookup {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (es : List ℕ)
    (hpos : ∀ e ∈ es, 0 < e) (horder : es.Pairwise (· ≥ ·)) (hB : compressed es ≤ limit)
    (hlen : es.length ≤ primes.length) : K (compressed es) = factorCount (compressed es) :=
  checked_table_correct K hC.one (fun u hp hne ho hb => (hC.checks u hp hne ho hb).1)
    es hpos horder hB hlen

private theorem source_lookup {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (n : ℕ) (hn : 1 < n) (hB : n ≤ limit) :
    K (compressed (shape n)) = factorCount n := by
  obtain ⟨t, hl⟩ := exists_base_length n hn
  obtain ⟨ho, hp, _, hlen, hb⟩ := shape_constraints n t hn hl hB
  exact (table_lookup hC (shape n) hp ho hb hlen).trans (count_shape n t (by omega) hl hB)

private theorem certified_limit_count {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (hS : SmallCertificates) :
    factorCount limit = 525030 := by
  have h := source_lookup hC limit (by decide) le_rfl
  rw [hS.shapeLimit, show compressed [7, 5, 2, 1, 1] = 59875200 by decide] at h
  exact h.symm.trans hC.count59875200

private theorem limit_skips (hS : SmallCertificates) : skips limit := by
  have hb := hS.basesLimit
  have hl : 4 < (bases limit).length := by rw [hb]; decide
  refine ⟨⟨4, hl⟩, ?_⟩
  rw [Nat.nth_prime_four_eq_eleven]
  have hget : (bases limit)[4] = 13 := by simp [hb]
  rw [hget]
  decide

private theorem certified_limit_record {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (hS : SmallCertificates) : WeakRecord limit := by
  apply weakRecord_iff.mpr
  refine ⟨by decide, fun n h0 hlt => ?_⟩
  rw [certified_limit_count hC hS]
  by_cases hn : n = 1
  · subst n
    change Nat.card (Factors 1) ≤ _
    have hbound : Nat.card (Factors (compressed ([] : List ℕ))) = 1 :=
      (table_lookup hC [] (by simp) (by simp) (by decide) (by decide)).symm.trans hC.one
    exact hbound.le.trans (by decide)
  · have hn' : 1 < n := by omega
    obtain ⟨t, hl⟩ := exists_base_length n hn'
    obtain ⟨ho, hp, hne, _, hb⟩ := shape_constraints n t hn' hl hlt.le
    rw [← source_lookup hC n hn' hlt.le]
    exact (hC.checks (shape n) hp hne ho hb).2.1

private theorem certified_exclusion {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (hS : SmallCertificates)
    {n : ℕ} (hlo : 4032 < n) (hhi : n < limit) (hs : skips n) :
    ¬ WeakRecord n := by
  intro hrecord
  have hrecord' := (weakRecord_iff.mp hrecord).2
  have hn : 1 < n := by omega
  obtain ⟨t, hl⟩ := exists_base_length n hn
  obtain ⟨ho, hp, hne, _, hb⟩ := shape_constraints n t hn hl hhi.le
  have hshape := hC.checks (shape n) hp hne ho hb
  have ht := source_lookup hC n hn hhi.le
  have hdef := defective_shape n t (by omega) hl hhi.le hs
  have h2880 : K 2880 = factorCount 2880 := by
    have h := source_lookup hC 2880 (by decide) (by decide)
    rw [hS.shape2880, show compressed [6, 2, 1] = 2880 by decide] at h
    exact h
  have h4320 : K 4320 = factorCount 4320 := by
    have h := source_lookup hC 4320 (by decide) (by decide)
    rw [hS.shape4320, show compressed [5, 3, 1] = 4320 by decide] at h
    exact h
  by_cases hearly : defective (shape n) ≤ 4032
  · rcases hshape.2.2.1 hearly with hslt | hsix
    · rw [ht, h2880] at hslt
      exact (not_lt_of_ge (hrecord' 2880 (by decide) (by omega))) hslt
    · have hnotlt : ¬ n < 4320 := fun h => hS.exclusion n hlo h hsix
      have hne4320 : n ≠ 4320 := by
        intro he
        subst n
        rw [hS.shape4320] at hsix
        contradiction
      have hgt4320 : 4320 < n := by omega
      have hnum : factorCount n = 289 := by
        rw [hsix, show compressed [6, 2, 1] = 2880 by decide] at ht
        exact ht.symm.trans hC.count2880
      have hnum' : factorCount 4320 = 382 := h4320.symm.trans hC.count4320
      have hc := hrecord' 4320 (by decide) hgt4320
      rw [hnum', hnum] at hc
      omega
  · obtain ⟨hw, hwcount⟩ := hshape.2.2.2 (by omega) (hdef.trans_lt hhi)
    let es := prev (defective (shape n))
    have hwlt : compressed es < n := hw.trans_le hdef
    have hwpos : 0 < compressed es := by
      unfold compressed
      apply poweredProduct_pos
      decide
    obtain ⟨hsorted, hpos, hlen⟩ := hC.previous (defective (shape n))
    have hwval := table_lookup hC es hpos hsorted (hwlt.le.trans hhi.le) hlen
    change K (compressed (shape n)) < K (compressed es) at hwcount
    rw [ht, hwval] at hwcount
    exact not_lt_of_ge (hrecord' (compressed es) hwpos hwlt) hwcount

/-- A checked finite certificate implies the exact OEIS intersection claim. -/
theorem certified_next_common_term {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (hS : SmallCertificates) :
    IsLeast CommonAfter4032 70761600 := by
  change IsLeast CommonAfter4032 limit
  refine ⟨⟨by decide, certified_limit_record hC hS, limit_skips hS⟩, ?_⟩
  rintro n ⟨hlo, hr, hs⟩
  by_contra! hlt
  exact certified_exclusion hC hS hlo hlt hs hr

theorem certified_proper_count {K : ℕ → ℕ} {prev : ℕ → List ℕ}
    (hC : NumericCertificate K prev) (hS : SmallCertificates) :
    properFactorCount 70761600 = 525029 := by
  change factorCount limit - 1 = 525029
  rw [certified_limit_count hC hS]

#print axioms certified_next_common_term
#print axioms certified_proper_count

end A402837
