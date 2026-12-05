import A402837Budget
import A402837PositiveShape

namespace A402837Bounds
open A402837Source A402837Order A402837Finite A402837

theorem count_shape (n t : Nat) (hn : n ≠ 0) (hl : (bases n).length=t+1) (hB : n≤limit) :
    Nat.card (Factors (compressed (shape n))) = Nat.card (Factors n) := by
  have hrepr := source_representation n hn
  have hlen : (exponents n).length = (bases n).length := by simp [exponents]
  have hbudget : (exponents n).length ≤ primes.length := by
    have := length_bound n t hn hl hB
    change (exponents n).length ≤ 9
    omega
  let p := listPrime (bases n) (exponents n) hlen.le
  have hp (i) : Nat.Prime (p i) := hrepr.2.2.1 _ (List.getElem_mem ..)
  have hi : Function.Injective p := by
    intro i j he
    have hh := ((n.primeFactors.sort_nodup (· ≤ ·)).get_inj_iff).mp he
    exact Fin.ext (congrArg (fun k : Fin (bases n).length => k.val) hh)
  have hnorm : key (exponents n) = compressed (shape n) := by
    unfold key shape
    rw [List.filter_eq_self.mpr (fun e he => by simpa using hrepr.2.2.2 e he),sort_impl_eq]
  have hnum : primeProduct p (exponents n).get = n :=
    ((poweredProduct_eq_get (bases n) (exponents n) hlen.le).symm.trans
      (implementation_same _ _)).trans ((cost_eq_product _ _).trans hrepr.1)
  simpa only [hnorm,hnum] using count_key_eq (exponents n) p hp hi hbudget

#print axioms count_shape
end A402837Bounds
