import A402837Mathematics
import A402837Subvectors
import A402837FiniteBase
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

namespace A402837

def admittedMultiplicities (sub : List ℕ) : List ℕ :=
  (List.range' 1 (positiveCoordinate sub)).filter (fun d => sub.all (fun e => e % d == 0))

def admittedPairs (es : List ℕ) : List (List ℕ × ℕ) :=
  (enumerateSubvectors es).flatMap fun u => (admittedMultiplicities u).map (u, ·)

private theorem mem_admittedMultiplicities {u : List ℕ} {r : ℕ} :
    r ∈ admittedMultiplicities u ↔ (∃ x ∈ u, 0 < x) ∧ 0 < r ∧ ∀ x ∈ u, r ∣ x := by
  by_cases hu : ∃ x ∈ u, 0 < x
  · simpa [hu, admittedMultiplicities] using contribution_loop_spec u hu r
  · have hnone : u.find? (fun x => decide (0 < x)) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simpa using (fun h => hu ⟨x, hx, h⟩ : ¬ 0 < x)
    simp [admittedMultiplicities, positiveCoordinate, hu, hnone]

private theorem mem_admittedPairs {es u : List ℕ} {r : ℕ} :
    (u, r) ∈ admittedPairs es ↔
      List.Forall₂ (· ≤ ·) u es ∧ (∃ x ∈ u, 0 < x) ∧ 0 < r ∧ ∀ x ∈ u, r ∣ x := by
  simp only [admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    mem_enumerateSubvectors, mem_admittedMultiplicities]
  constructor
  · rintro ⟨v, hv, t, ht, rfl, rfl⟩
    exact ⟨hv, ht⟩
  · rintro ⟨hu, hr⟩
    exact ⟨u, hu, r, hr, rfl, rfl⟩

private theorem admittedPairs_nodup (es : List ℕ) : (admittedPairs es).Nodup := by
  rw [admittedPairs, List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
    exact (List.nodup_range' 1).filter _
  · apply (enumerateSubvectors_nodup es).imp
    intro u v h
    apply List.disjoint_left.mpr
    rintro ⟨x, r⟩ hx hx'
    obtain ⟨a, _, eq₁⟩ := List.mem_map.mp hx
    obtain ⟨b, _, eq₂⟩ := List.mem_map.mp hx'
    exact h ((Prod.mk.inj eq₁).1.trans (Prod.mk.inj eq₂).1.symm)

private def listAt (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

private theorem listAt_eq_get (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    listAt xs i = xs.get ⟨i, hi⟩ := by simp [listAt, hi]

private def listCutEquiv (es : List ℕ) :
    ExponentCut es.get ≃ {s : List ℕ × ℕ // s ∈ admittedPairs es} where
  toFun s := ⟨(List.ofFn s.val.1, s.val.2), by
    apply mem_admittedPairs.mpr
    refine ⟨?_, ?_, s.property.2.1, ?_⟩
    · apply List.forall₂_iff_get.mpr
      refine ⟨by simp, ?_⟩
      intro i hu he
      simpa using s.property.2.2.1 ⟨i, he⟩
    · obtain ⟨i, hi⟩ := s.property.1
      exact ⟨s.val.1 i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact s.property.2.2.2 i⟩
  invFun s := ⟨(fun i => listAt s.val.1 i.val, s.val.2), by
    obtain ⟨hu, hpos, hr, hdvd⟩ := mem_admittedPairs.mp s.property
    have hlen := hu.length_eq
    refine ⟨?_, hr, ?_, ?_⟩
    · obtain ⟨x, hx, hxp⟩ := hpos
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hlen ▸ hi⟩, by simpa [listAt_eq_get _ _ hi] using hxp⟩
    · intro i
      have hi : i.val < s.val.1.length := by rw [hlen]; exact i.isLt
      change listAt s.val.1 i.val ≤ es.get i
      rw [listAt_eq_get _ _ hi]
      exact hu.get hi i.isLt
    · intro i
      have hi : i.val < s.val.1.length := by rw [hlen]; exact i.isLt
      change s.val.2 ∣ listAt s.val.1 i.val
      rw [listAt_eq_get _ _ hi]
      exact hdvd _ (List.get_mem _ _)⟩
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change listAt (List.ofFn s.val.1) i.val = s.val.1 i
      rw [listAt_eq_get _ _ (by simp)]
      simp
    · rfl
  right_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · change List.ofFn (fun i : Fin es.length => listAt s.val.1 i.val) = s.val.1
      obtain ⟨hu, _, _, _⟩ := mem_admittedPairs.mp s.property
      have hlen := hu.length_eq
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        rw [List.getElem_ofFn, listAt_eq_get _ _ hj]
        rfl
    · rfl

def listContribution (u : List ℕ) : ℕ :=
  (admittedMultiplicities u).foldl (fun acc r => acc + u.sum / r) 0

def listRecurrence (known : List ℕ → ℕ) (es : List ℕ) : ℕ :=
  (enumerateSubvectors es).foldl (fun total sub =>
    let w := listContribution sub
    if w = 0 then total else total + w * known (es.zipWith (· - ·) sub)) 0

theorem listRecurrence_congr (f g : List ℕ → ℕ) (es : List ℕ)
    (h : ∀ u ∈ enumerateSubvectors es, listContribution u ≠ 0 →
      f (es.zipWith (· - ·) u) = g (es.zipWith (· - ·) u)) :
    listRecurrence f es = listRecurrence g es := by
  unfold listRecurrence
  have aux (xs : List (List ℕ)) (acc : ℕ) (hs : xs ⊆ enumerateSubvectors es) :
      xs.foldl (fun total sub =>
        let w := listContribution sub
        if w = 0 then total else total + w * f (es.zipWith (· - ·) sub)) acc =
      xs.foldl (fun total sub =>
        let w := listContribution sub
        if w = 0 then total else total + w * g (es.zipWith (· - ·) sub)) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have htail : xs ⊆ enumerateSubvectors es := fun _ ha => hs (List.mem_cons_of_mem _ ha)
      by_cases hw : listContribution x = 0
      · simpa [hw] using ih acc htail
      · have hx := h x (hs (by simp)) hw
        simp only [if_neg hw, hx]
        exact ih _ htail
  exact aux _ _ (fun _ hx => hx)

theorem contribution_nonzero_implies_nonzero_subvector (u : List ℕ)
    (h : listContribution u ≠ 0) : ∃ x ∈ u, 0 < x := by
  by_contra hm
  have hf : u.find? (fun x => decide (0 < x)) = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    simpa using (fun h => hm ⟨x, hx, h⟩ : ¬ 0 < x)
  exact h (by simp [listContribution, admittedMultiplicities, positiveCoordinate, hf])

private theorem foldl_add_sum {α : Type*} (xs : List α) (f : α → ℕ) (z : ℕ) :
    xs.foldl (fun acc x => acc + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem map_sum_mul {α : Type*} (xs : List α) (f : α → ℕ) (a : ℕ) :
    (xs.map (fun x => f x * a)).sum = (xs.map f).sum * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

private theorem admittedPairs_sum (known : List ℕ → ℕ) (es : List ℕ) :
    ((admittedPairs es).map (fun t => (t.1.sum / t.2) * known (es.zipWith (· - ·) t.1))).sum =
      listRecurrence known es := by
  unfold admittedPairs listRecurrence
  have h : ∀ (xs : List (List ℕ)) (acc : ℕ),
      xs.foldl (fun total sub =>
        let w := listContribution sub
        if w = 0 then total else total + w * known (es.zipWith (· - ·) sub)) acc =
        xs.foldl (fun acc sub => acc + listContribution sub * known (es.zipWith (· - ·) sub)) acc := by
    intro xs acc
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hw : listContribution x = 0 <;> simp [hw, ih]
  rw [h, foldl_add_sum, Nat.zero_add]
  generalize enumerateSubvectors es = xs
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih, List.map_map]
    change ((admittedMultiplicities u).map (fun r => (u.sum / r) *
      known (es.zipWith (· - ·) u))).sum + _ = _
    rw [map_sum_mul, listContribution, foldl_add_sum, Nat.zero_add]

noncomputable def countAtList {k : ℕ} (p : Fin k → ℕ) (xs : List ℕ) : ℕ :=
  Nat.card (Factors (primeProduct p (fun i => listAt xs i.val)))

theorem countAtList_eq_get (es : List ℕ) (p : Fin es.length → ℕ) :
    countAtList p es = Nat.card (Factors (primeProduct p es.get)) := by
  unfold countAtList
  congr 3
  funext i
  exact listAt_eq_get _ _ i.isLt

private theorem listAt_zip_ofFn (es : List ℕ) (u : Fin es.length → ℕ) (i : Fin es.length) :
    listAt (es.zipWith (· - ·) (List.ofFn u)) i.val = es.get i - u i := by
  have hi : i.val < (es.zipWith (· - ·) (List.ofFn u)).length := by
    simp [List.length_zipWith]
  rw [listAt_eq_get _ _ hi]
  change (es.zipWith (· - ·) (List.ofFn u))[i.val] = _
  simp

/-- The checked list recurrence computes the actual unordered factorization count
when the lookup is interpreted as the count of the indicated exponent vectors. -/
theorem recurrence_on_lists (es : List ℕ) (p : Fin es.length → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    es.sum * countAtList p es = listRecurrence (countAtList p) es := by
  let : Finite (ExponentCut es.get) := exponentCutFinite p _ hp hinj
  let : Fintype (ExponentCut es.get) := Fintype.ofFinite _
  let : Fintype {s : List ℕ × ℕ // s ∈ admittedPairs es} :=
    Fintype.ofFinset (admittedPairs es).toFinset (fun _ => List.mem_toFinset)
  have hsum : ∑ i, es.get i = es.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  have hcount : countAtList p es = Nat.card (Factors (primeProduct p es.get)) := by
    exact countAtList_eq_get es p
  calc
    es.sum * countAtList p es =
        ∑ s : ExponentCut es.get,
          ((∑ i, s.val.1 i) / s.val.2) *
            Nat.card (Factors (primeProduct p (fun i => es.get i - s.val.1 i))) := by
      rw [← hsum, hcount]
      exact recurrence_on_exponents p _ hp hinj
    _ = ∑ t : {s : List ℕ × ℕ // s ∈ admittedPairs es},
          (t.val.1.sum / t.val.2) * countAtList p (es.zipWith (· - ·) t.val.1) := by
      refine Fintype.sum_equiv (listCutEquiv es) _ _ ?_
      intro s
      change _ = ((List.ofFn s.val.1).sum / s.val.2) *
        countAtList p (es.zipWith (· - ·) (List.ofFn s.val.1))
      rw [List.sum_ofFn]
      unfold countAtList
      congr 4
      funext i
      exact (listAt_zip_ofFn es s.val.1 i).symm
    _ = ((admittedPairs es).map (fun t => (t.1.sum / t.2) *
          countAtList p (es.zipWith (· - ·) t.1))).sum := by
      let f (t : List ℕ × ℕ) := (t.1.sum / t.2) * countAtList p (es.zipWith (· - ·) t.1)
      change (∑ t : {s : List ℕ × ℕ // s ∈ admittedPairs es}, f t.val) =
        ((admittedPairs es).map f).sum
      exact (Finset.sum_subtype (p := fun x => x ∈ admittedPairs es)
        (admittedPairs es).toFinset (fun _ => List.mem_toFinset) f).symm.trans
        (List.sum_toFinset _ (admittedPairs_nodup es))
    _ = _ := admittedPairs_sum _ _

private theorem subvectors_agree (es : List ℕ) :
    A402837Finite.subvectors es = enumerateSubvectors es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [A402837Finite.subvectors, enumerateSubvectors, ih]

/-- The numerical certificate uses the same list recurrence with a lookup keyed
by the canonical representative of each exponent vector. -/
theorem recurrence_implementation_agrees (known : ℕ → ℕ) (es : List ℕ) :
    A402837Finite.recurrence known es =
      listRecurrence (fun us => known (A402837Finite.key us)) es := by
  unfold A402837Finite.recurrence listRecurrence
  rw [subvectors_agree]
  rfl

#print axioms listCutEquiv
#print axioms recurrence_on_lists
#print axioms recurrence_implementation_agrees

end A402837
