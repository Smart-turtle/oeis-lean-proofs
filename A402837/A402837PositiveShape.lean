import A402837Mathematics
import A402837FiniteBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fintype

namespace A402837

private abbrev Active {k : ℕ} (u : Fin k → ℕ) := {i : Fin k // 0 < u i}

private def activeLabel {k : ℕ} (u : Fin k → ℕ) (i : Active u) : {r : ℕ // 0 < r} :=
  ⟨u i.val, i.property⟩

private theorem count_ofFn_card {k : ℕ} (u : Fin k → ℕ) (r : ℕ) :
    (List.ofFn u).count r = Nat.card {i : Fin k // u i = r} := by
  classical
  let : Fintype {i : Fin k // u i = r} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  have aux (n : ℕ) (v : Fin n → ℕ) :
      (List.ofFn v).count r = ∑ i, (if v i = r then 1 else 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
      simp [Nat.add_comm]
  exact aux k u

private def activeFiberEquiv {k : ℕ} (u : Fin k → ℕ) (r : {r : ℕ // 0 < r}) :
    {i : Active u // activeLabel u i = r} ≃ {i : Fin k // u i = r.val} where
  toFun i := ⟨i.val.val, congrArg Subtype.val i.property⟩
  invFun i := ⟨⟨i.val, i.property.symm ▸ r.property⟩, Subtype.ext i.property⟩
  left_inv _i := Subtype.ext (Subtype.ext rfl)
  right_inv _i := Subtype.ext rfl

private theorem product_on_active {k : ℕ} (p u : Fin k → ℕ) :
    primeProduct p u = ∏ i : Active u, p i.val ^ u i.val := by
  classical
  let t := Finset.univ.filter (fun i => 0 < u i)
  have ht (i : Fin k) : i ∈ t ↔ 0 < u i := by simp [t]
  calc
    primeProduct p u = ∏ i ∈ t, p i ^ u i := by
      symm
      unfold primeProduct
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have he : u i = 0 := by have := mt (ht i).mpr hi; omega
      simp [he]
    _ = _ := Finset.prod_subtype (p := fun i => 0 < u i) t ht (fun i => p i ^ u i)

/-- Only the multiplicities of positive exponents affect the number of
multiplicative partitions. This covers both sorting and removing zeros. -/
theorem factor_count_same_positive_shape {k m : ℕ}
    (p u : Fin k → ℕ) (q v : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp' : Function.Injective p) (hq' : Function.Injective q)
    (hshape : ∀ r : ℕ, 0 < r → (List.ofFn u).count r = (List.ofFn v).count r) :
    Nat.card (Factors (primeProduct p u)) = Nat.card (Factors (primeProduct q v)) := by
  classical
  let choices (r : {r : ℕ // 0 < r}) :
      {i : Active u // activeLabel u i = r} ≃ {i : Active v // activeLabel v i = r} :=
    (activeFiberEquiv u r).trans ((Fintype.equivOfCardEq (by
      have h := (count_ofFn_card u r.val).symm.trans
        ((hshape r.val r.property).trans (count_ofFn_card v r.val))
      simpa only [Nat.card_eq_fintype_card] using h)).trans (activeFiberEquiv v r).symm)
  let σ : Active u ≃ Active v := Equiv.ofFiberEquiv choices
  have hσ (i : Active u) : v (σ i).val = u i.val :=
    congrArg Subtype.val (Equiv.ofFiberEquiv_map choices i)
  have hu : primeProduct p u = ∏ i : Active u, p i.val ^ u i.val := product_on_active p u
  have hv : primeProduct q v = ∏ j : Active u, q (σ j).val ^ u j.val := by
    rw [product_on_active]
    rw [← Equiv.prod_comp σ (fun j : Active v => q j.val ^ v j.val)]
    simp [hσ]
  rw [hu, hv]
  exact factor_count_same_exponents (fun i : Active u => p i.val)
    (fun i : Active u => q (σ i).val) (fun i => hp i.val) (fun i => hq (σ i).val)
    (fun _ _ h => Subtype.ext (hp' h))
    (fun _ _ h => σ.injective (Subtype.ext (hq' h))) (fun i => u i.val)

def listPrime (ps es : List ℕ) (h : es.length ≤ ps.length) (i : Fin es.length) : ℕ :=
  ps.get ⟨i.val, i.isLt.trans_le h⟩

theorem poweredProduct_eq_get (ps es : List ℕ) (h : es.length ≤ ps.length) :
    A402837Finite.poweredProduct ps es = primeProduct (listPrime ps es h) es.get := by
  induction es generalizing ps with
  | nil => simp [A402837Finite.poweredProduct, primeProduct]
  | cons e es ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      rw [A402837Finite.poweredProduct]
      change _ = ∏ i : Fin (es.length + 1), listPrime (p :: ps) (e :: es) h i ^ (e :: es).get i
      rw [Fin.prod_univ_succ]
      simp only [listPrime, List.get_cons_zero, List.get_cons_succ']
      congr 1
      exact ih ps (Nat.le_of_succ_le_succ h)

private theorem insertDescending_perm (d : ℕ) (es : List ℕ) :
    (A402837Finite.insertDescending d es).Perm (d :: es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [A402837Finite.insertDescending]
    split
    · rfl
    · exact (ih.cons e).trans (List.Perm.swap d e es)

private theorem foldDescending_perm (es : List ℕ) :
    (es.foldr A402837Finite.insertDescending []).Perm es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact (insertDescending_perm _ _).trans (ih.cons _)

theorem listPrime_prime (es : List ℕ) (h : es.length ≤ A402837Finite.primes.length)
    (i : Fin es.length) : (listPrime A402837Finite.primes es h i).Prime := by
  have hm : listPrime A402837Finite.primes es h i ∈ A402837Finite.primes := List.get_mem _ _
  unfold A402837Finite.primes at *
  simp at hm
  rcases hm with he | he | he | he | he | he | he | he | he <;> rw [he] <;> decide

theorem listPrime_injective (es : List ℕ) (h : es.length ≤ A402837Finite.primes.length) :
    Function.Injective (listPrime A402837Finite.primes es h) := by
  intro a b hab
  have hz := (by decide : A402837Finite.primes.Nodup).get_inj_iff.mp hab
  exact Fin.ext (congrArg (fun j : Fin A402837Finite.primes.length => j.val) hz)

def normalize (us : List ℕ) : List ℕ :=
  (us.filter (0 < ·)).foldr A402837Finite.insertDescending []

theorem normalize_length_le (us : List ℕ) : (normalize us).length ≤ us.length :=
  (foldDescending_perm _).length_eq.trans_le (List.length_filter_le _ _)

theorem normalize_positive (us : List ℕ) : ∀ x ∈ normalize us, 0 < x := by
  intro x hx
  have hm := (foldDescending_perm (us.filter (0 < ·))).mem_iff.mp hx
  exact of_decide_eq_true (List.mem_filter.mp hm).2

private theorem insertDescending_sorted (d : ℕ) (es : List ℕ) (hs : es.Pairwise (· ≥ ·)) :
    (A402837Finite.insertDescending d es).Pairwise (· ≥ ·) := by
  induction es with
  | nil => simp [A402837Finite.insertDescending]
  | cons e es ih =>
    simp only [A402837Finite.insertDescending]
    split
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact Nat.le_trans ((List.pairwise_cons.mp hs).1 _ hx) h, hs⟩
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih (List.pairwise_cons.mp hs).2⟩
      rcases List.mem_cons.mp ((insertDescending_perm d es).mem_iff.mp hx) with rfl | hx
      · omega
      · exact (List.pairwise_cons.mp hs).1 x hx

theorem normalize_sorted (us : List ℕ) : (normalize us).Pairwise (· ≥ ·) := by
  unfold normalize
  induction us.filter (0 < ·) with
  | nil => simp
  | cons e es ih => exact insertDescending_sorted e _ ih

theorem normalize_sum (us : List ℕ) : (normalize us).sum = us.sum := by
  have hf (xs : List ℕ) : (xs.filter (0 < ·)).sum = xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x = 0
      · simp [hx, ih]
      · have hpos : 0 < x := by omega
        simp [hpos, ih]
  exact (foldDescending_perm _).sum_eq.trans (hf us)

/-- The arithmetic lookup key represents the same positive exponent multiset. -/
theorem count_key_eq (us : List ℕ) (p : Fin us.length → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hlen : us.length ≤ A402837Finite.primes.length) :
    Nat.card (Factors (A402837Finite.key us)) = Nat.card (Factors (primeProduct p us.get)) := by
  let normalized := (us.filter (0 < ·)).foldr A402837Finite.insertDescending []
  have hperm : normalized.Perm (us.filter (0 < ·)) := foldDescending_perm _
  have hlen' : normalized.length ≤ A402837Finite.primes.length :=
    hperm.length_eq.trans_le (List.length_filter_le _ _ |>.trans hlen)
  let q := listPrime A402837Finite.primes normalized hlen'
  have hq (i : Fin normalized.length) : (q i).Prime := by
    have hm : q i ∈ A402837Finite.primes := List.get_mem _ _
    simp [A402837Finite.primes] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hqinj : Function.Injective q := by
    intro a b h
    have hz := (by decide : A402837Finite.primes.Nodup).get_inj_iff.mp h
    exact Fin.ext (congrArg (fun j : Fin A402837Finite.primes.length => j.val) hz)
  have hkey : A402837Finite.key us = primeProduct q normalized.get :=
    poweredProduct_eq_get _ _ _
  rw [hkey]
  apply factor_count_same_positive_shape q normalized.get p us.get hq hp hqinj hinj
  intro r hr
  rw [List.ofFn_get, List.ofFn_get, hperm.count_eq]
  exact List.count_filter (by simp [hr])

#print axioms factor_count_same_positive_shape
#print axioms count_key_eq

end A402837
