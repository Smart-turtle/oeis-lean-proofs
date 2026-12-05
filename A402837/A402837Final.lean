import A402837FinalCore
import A402837Small
import A402837FiniteCertificate
import A402837RecordWitness

namespace A402837

open A402837Bounds A402837Finite

private theorem numerical_certificate : NumericCertificate known previousRecord := by
  refine ⟨values.1, values.2.2.2.1, values.2.2.1, values.2.2.2.2.1,
    previousRecord_spec, ?_⟩
  intro es hp hne hsort hbudget
  have h := certify_of_fits hp hne hsort hbudget
  by_cases hearly : defective es ≤ 4032
  · have h' : checked known es = true ∧ known (compressed es) ≤ 525030 ∧
        (known (compressed es) < known 2880 ∨ es = [6, 2, 1]) := by
      simpa [certifyShape, hearly, and_assoc] using h
    exact ⟨h'.1, h'.2.1, fun _ => h'.2.2, fun hn _ => (not_lt_of_ge hearly hn).elim⟩
  · by_cases hlate : defective es < limit
    · have h' : checked known es = true ∧ known (compressed es) ≤ 525030 ∧
          (compressed (previousRecord (defective es)) < defective es ∧
            known (compressed es) < known (compressed (previousRecord (defective es)))) := by
        simpa [certifyShape, hearly, hlate, and_assoc] using h
      exact ⟨h'.1, h'.2.1, fun n => (hearly n).elim, fun _ _ => h'.2.2⟩
    · have h' : checked known es = true ∧ known (compressed es) ≤ 525030 := by
        simpa [certifyShape, hearly, hlate] using h
      exact ⟨h'.1, h'.2, fun n => (hearly n).elim, fun _ n => (hlate n).elim⟩

private theorem small_certificate : SmallCertificates :=
  ⟨exception_excluded, endpoint_2880.1, endpoint_4320.1,
    endpoint_70761600.1, endpoint_70761600.2⟩

/-- The least integer strictly above 4032 in both OEIS A402837 and A080259. -/
theorem next_common_term : IsLeast CommonAfter4032 70761600 :=
  certified_next_common_term numerical_certificate small_certificate

/-- The number of proper factorizations at the newly found common term. -/
theorem proper_factorization_count : properFactorCount 70761600 = 525029 :=
  certified_proper_count numerical_certificate small_certificate

#print axioms next_common_term
#print axioms proper_factorization_count

end A402837
