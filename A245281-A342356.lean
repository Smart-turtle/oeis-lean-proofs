import Mathlib.Data.Nat.Prime.Basic
import Lean

/-!
# Shared digits and common divisors in OEIS A245281 and A342356

https://oeis.org/A245281
https://oeis.org/A342356

The greedy rule gives a permutation of the integers at least two from
any seed at least two. A245281 starts at two. A342356 starts with one
followed by the same greedy rule with seed ten.
-/

namespace SharedDigitFactor

/-- The digit occurs in the ordinary decimal expansion, with no padding. -/
def Digit (d n : Nat) : Prop := ∃ k, 10^k ≤ n ∧ (n/10^k)%10=d

def CoversAllDigits (n : Nat) : Prop := ∀ d < 10, Digit d n

def Related (x y : Nat) : Prop := 1 < x.gcd y ∧ ∃ d, Digit d x ∧ Digit d y

def Eligible (a : Nat → Nat) (n m : Nat) : Prop :=
  1 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ Related (a n) m

/-- The shared-digit, common-factor rule from an arbitrary initial term. -/
def Greedy (seed : Nat) (a : Nat → Nat) : Prop :=
  a 0 = seed ∧ ∀ n, Eligible a n (a (n+1)) ∧
    ∀ m, Eligible a n m → a (n+1) ≤ m

private theorem unitsDigit {x : Nat} (hx : 0 < x) : Digit (x%10) x := by
  exact ⟨0, by simpa using (show 1 ≤ x by omega), by simp⟩

private theorem digit_lt {d x : Nat} (h : Digit d x) : d < 10 := by
  obtain ⟨k, _, rfl⟩ := h
  exact Nat.mod_lt _ (by decide)

private theorem gcd_gt_one {d x y : Nat} (h : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  Nat.lt_of_lt_of_le h (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private theorem positive {s : Nat} (hs : 1 < s) {a : Nat → Nat}
    (ha : Greedy s a) : ∀ n, 1 < a n
  | 0 => by rwa [ha.1]
  | n+1 => (ha.2 n).1.1

private theorem injective {s : Nat} {a : Nat → Nat} (ha : Greedy s a) : Function.Injective a := by
  intro i j hij
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · cases j with
    | zero => omega
    | succ j => exact False.elim ((ha.2 j).1.2.1 i (by omega) hij)
  · exact eq
  · cases i with
    | zero => omega
    | succ i => exact False.elim ((ha.2 i).1.2.1 j (by omega) hij.symm)

private theorem prefixBound (a : Nat → Nat) (N : Nat) :
    ∃ B, ∀ i < N, a i ≤ B := by
  induction N with
  | zero => exact ⟨0, fun i h => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B (a N), ?_⟩
    intro i hi
    by_cases he : i = N
    · subst i; omega
    · have := h i (by omega)
      omega

private theorem eventuallyAbove (a : Nat → Nat) (ha : Function.Injective a) (B : Nat) :
    ∃ N, ∀ n ≥ N, B < a n := by
  classical
  have tailAvoid : ∀ v, ∃ N, ∀ n ≥ N, a n ≠ v := by
    intro v
    by_cases hv : ∃ n, a n = v
    · obtain ⟨i, hi⟩ := hv
      refine ⟨i+1, ?_⟩
      intro n hn he
      have := ha (he.trans hi.symm)
      omega
    · exact ⟨0, fun n _ he => hv ⟨n, he⟩⟩
  induction B with
  | zero =>
    obtain ⟨N,hN⟩ := tailAvoid 0
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := tailAvoid (B+1)
    exact ⟨max N M, fun n hn => by
      have := hN n (by omega)
      have := hM n (by omega)
      omega⟩

private theorem visited {s : Nat} {a : Nat → Nat} (ha : Greedy s a) {m : Nat}
    (hm : 1 < m) (frequent : ∀ N, ∃ n, N ≤ n ∧ Related (a n) m) :
    ∃ n, a n = m := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨N,hN⟩ := eventuallyAbove a (injective ha) m
  obtain ⟨n,hn,rel⟩ := frequent N
  have hlo := hN (n+1) (by omega)
  have hhi := (ha.2 n).2 m ⟨hm, fun i _ he => missing ⟨i,he⟩, rel⟩
  omega



/-- Every number above 10^10 with the prescribed ten-digit tail has all digits. -/
theorem coversOfRemainder {p : Nat} (hbig : 10000000000 ≤ p)
    (hr : p % 10000000000 = 123456789) : CoversAllDigits p := by
  intro d hd
  let k := 9 - d
  have hk : k + 1 ≤ 10 := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · have hp := Nat.pow_le_pow_right (show (0 : Nat) < 10 by decide)
      (show k ≤ 10 by omega)
    change (10 : Nat) ^ 10 ≤ p at hbig
    omega
  have place : (10 : Nat) ^ 10 = (10 ^ k) * (10 * 10 ^ (10 - (k + 1))) := by
    calc
      (10 : Nat) ^ 10 = 10 ^ (k + 1 + (10 - (k + 1))) := by
        exact congrArg (fun n : Nat => (10 : Nat) ^ n) (by omega)
      _ = _ := by rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have numEq : p = 10 ^ k * (10 * (10 ^ (10 - (k+1)) * (p / 10000000000))) + 123456789 := by
    have H := Nat.div_add_mod p 10000000000
    rw [hr] at H
    change (10 : Nat) ^ 10 * (p / 10000000000) + 123456789 = p at H
    rw [place] at H
    simpa only [Nat.mul_assoc] using H.symm
  rw [numEq]
  rw [Nat.mul_add_div (Nat.pow_pos (show 0 < (10 : Nat) by decide)), Nat.add_mod]
  simp only [Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide




/-- A prescribed positive divisor has arbitrarily large multiples containing all digits. -/
private theorem largeMultiple (D B : Nat) (hD : 0 < D) :
    ∃ x, B < x ∧ D ∣ x ∧ CoversAllDigits x := by
  let c : Nat := 10123456789
  let k := B+D+1
  let T : Nat := 10^k
  let v := c*T
  let r := D - v%D
  let x := v+r
  have ht : k < T := Nat.lt_pow_self (by decide)
  have hv : T ≤ v := by
    dsimp [v]
    have h := Nat.mul_le_mul_right T (show 1 ≤ c by decide)
    simpa using h
  refine ⟨x, by dsimp [x,k] at *; omega, ?_, ?_⟩
  · refine ⟨v/D+1, ?_⟩
    have he := Nat.div_add_mod v D
    have hm := Nat.mod_lt v hD
    change v+(D-v%D) = D*(v/D+1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro d hd
    obtain ⟨j,hj,hval⟩ := coversOfRemainder (p:=c) (by decide) (by decide) d hd
    have hdv : x/T=c := by
      change (c*T+r)/T=c
      rw [Nat.mul_comm c T, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by dsimp [r,k] at *; omega)]
    have hp : 10^j*T ≤ x := by
      have h := Nat.mul_le_mul_right T hj
      change 10^j*T ≤ c*T+r
      omega
    refine ⟨k+j, ?_, ?_⟩
    · simpa [Nat.pow_add, T, Nat.mul_comm] using hp
    · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdv]
      exact hval

/-- A prime larger than eleven can match any last digit using a multiplier from 2 to 11. -/
private theorem smallMultiplier {p d : Nat} (hp : p.Prime) (hp11 : 11 < p) (hd : d < 10) :
    ∃ t, 2 ≤ t ∧ t ≤ 11 ∧ (p*t)%10=d := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have h5 : ¬ 5 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hcases : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h2 h5
    omega
  have chooseMultiplier : ∀ r d : Fin 10, r.val ∈ ([1,3,7,9] : List Nat) →
      ∃ t : Fin 12, 2 ≤ t.val ∧ (r.val*t.val)%10=d.val := by decide
  obtain ⟨t,hlo,ht⟩ := chooseMultiplier ⟨p%10,Nat.mod_lt _ (by decide)⟩ ⟨d,hd⟩ (by simpa using hcases)
  refine ⟨t.val,hlo,by have := t.isLt; omega, ?_⟩
  simp only at ht
  rwa [← Nat.mod_mul_mod]

private theorem eventuallyNoSmallFactors {a : Nat → Nat}
    (h : ∀ p : Nat, p.Prime → ∃ N, ∀ n ≥ N, ¬ p ∣ a n) (bound : Nat) :
    ∃ N, ∀ n ≥ N, ∀ p ≤ bound, Nat.Prime p → ¬ p ∣ a n := by
  induction bound with
  | zero => exact ⟨0, fun _ _ _ hp hpr => (by have := hpr.two_le; omega)⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hp : (B+1).Prime
    · obtain ⟨M,hM⟩ := h _ hp
      refine ⟨max N M, fun n hn p hpB hp' => ?_⟩
      by_cases he : p = B+1
      · exact he ▸ hM n (by omega)
      · exact hN n (by omega) p (by omega) hp'
    · refine ⟨N, fun n hn p hpB hp' => ?_⟩
      have : p ≠ B+1 := fun he => hp (he ▸ hp')
      exact hN n hn p (by omega) hp'

private theorem recurrentPrime {s : Nat} (hs : 1 < s) {a : Nat → Nat} (ha : Greedy s a) :
    ∃ p, Nat.Prime p ∧ ∀ N, ∃ n ≥ N, p ∣ a n := by
  classical
  by_contra hbad
  push Not at hbad
  obtain ⟨N,hN⟩ := eventuallyNoSmallFactors hbad 11
  obtain ⟨B,hB⟩ := prefixBound a N
  obtain ⟨M,hM⟩ := eventuallyNoSmallFactors hbad (max B 11)
  have nextPrime (n : Nat) (hn : max N M ≤ n) : (a (n+1)).Prime := by
    let p := (a n).minFac
    have hp : p.Prime := Nat.minFac_prime (by have := positive hs ha n; omega)
    have hpd : p ∣ a n := Nat.minFac_dvd _
    have hlt : max B 11 < p := by
      by_contra hlarge
      exact hM n (by omega) p (by omega) hp hpd
    obtain ⟨t, ht₂, ht₁₁, hdigit⟩ := smallMultiplier hp (by omega) (Nat.mod_lt (a n) (by decide))
    have hprod : p ≤ p*t := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ t by omega)
    obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    have hq11 := Nat.le_trans (Nat.le_of_dvd (by omega) hqt) ht₁₁
    have hfresh : ∀ i ≤ n, a i ≠ p*t := by
      intro i _ he
      by_cases hi : i < N
      · have hv := hB i hi
        omega
      · exact hN i (by omega) q hq11 hq (he ▸ Nat.dvd_mul_left_of_dvd hqt p)
    have hrel : Related (a n) (p*t) := by
      have hd := unitsDigit (x:=p*t) (by omega)
      rw [hdigit] at hd
      exact ⟨gcd_gt_one hp.one_lt hpd (Nat.dvd_mul_right _ _) (by have := positive hs ha n; omega),
        _, unitsDigit (by have := positive hs ha n; omega), hd⟩
    have hsize := (ha.2 n).2 (p*t) ⟨by omega, hfresh, hrel⟩
    have hGcd := (ha.2 n).1.2.2.1
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show (a n).gcd (a (n+1)) ≠ 1 by omega)
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le (Nat.dvd_trans hrd (Nat.gcd_dvd_left ..))
    obtain ⟨u,hu⟩ := Nat.dvd_trans hrd (Nat.gcd_dvd_right (a n) (a (n+1)))
    have hu₁ : 1 ≤ u := by
      by_contra h
      have hu0 : u=0 := by omega
      have ha' := positive hs ha (n+1)
      rw [hu,hu0,Nat.mul_zero] at ha'
      omega
    by_cases he : u = 1
    · rwa [hu,he,Nat.mul_one]
    · obtain ⟨v,hvp,hvd⟩ := Nat.exists_prime_and_dvd he
      have hu₁₁ : u ≤ 11 := by
        by_contra hh
        have hp' := Nat.mul_lt_mul_of_pos_left (show t < u by omega) hp.pos
        have hpr' := Nat.mul_le_mul_right u hpr
        omega
      have hv₁₁ := Nat.le_trans (Nat.le_of_dvd (by omega) hvd) hu₁₁
      exact (hN (n+1) (by omega) v hv₁₁ hvp (hu ▸ Nat.dvd_mul_left_of_dvd hvd r)).elim
  let n := max N M
  have hp := nextPrime n (by omega)
  have hq := nextPrime (n+1) (by omega)
  have hrel := (ha.2 (n+1)).1.2.2.1
  have fresh := (ha.2 (n+1)).1.2.1 (n+1) (by omega)
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left (a (n+1)) (a (n+1+1))) with he | he
  · omega
  · have hd : a (n+1) ∣ a (n+1+1) := he ▸ Nat.gcd_dvd_right (a (n+1)) (a (n+1+1))
    rcases (Nat.dvd_prime hq).mp hd with he' | he'
    · have := hp.one_lt; omega
    · exact fresh he'

private theorem recurrentDigit {a : Nat → Nat} (hpos : ∀ n, 1 < a n) {p : Nat}
    (hp : ∀ N, ∃ n ≥ N, p ∣ a n) : ∃ d, ∀ N, ∃ n ≥ N, p ∣ a n ∧ Digit d (a n) := by
  classical
  by_contra hbad
  push Not at hbad
  have avoid (b : Nat) : ∃ N, ∀ n ≥ N, p ∣ a n → ∀ d < b, ¬ Digit d (a n) := by
    induction b with
    | zero => exact ⟨0, by omega⟩
    | succ b ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := hbad b
      refine ⟨max N M, fun n hn hd d hdb => ?_⟩
      by_cases he : d=b
      · exact he ▸ hM n (by omega) hd
      · exact hN n (by omega) hd d (by omega)
  obtain ⟨N,hN⟩ := avoid 10
  obtain ⟨n,hn,hd⟩ := hp N
  exact hN n hn hd _ (Nat.mod_lt _ (by decide)) (unitsDigit (by have := hpos n; omega))

theorem permutation_of_greedy {s : Nat} (hs : 1 < s) {a : Nat → Nat} (ha : Greedy s a) :
    (∀ n, 1 < a n) ∧ Function.Injective a ∧ ∀ m, 1 < m → ∃ n, a n = m := by
  have hpos := positive hs ha
  refine ⟨hpos, injective ha, fun m hm => ?_⟩
  obtain ⟨p,hp,hfreq⟩ := recurrentPrime hs ha
  obtain ⟨d,hfreq'⟩ := recurrentDigit hpos hfreq
  have hd : d < 10 := by
    obtain ⟨n, _, _, hn⟩ := hfreq' 0
    exact digit_lt hn
  have visitSmall (v : Nat) (hv : 1 < v) (hdiv : p ∣ v) (hDigit : Digit d v) : ∃ n, a n=v := by
    apply visited ha hv
    intro B
    obtain ⟨n,hn,hpn,hdn⟩ := hfreq' B
    exact ⟨n,hn,gcd_gt_one hp.one_lt hpn hdiv (by have := hpos n; omega),d,hdn,hDigit⟩
  apply visited ha hm
  intro N
  obtain ⟨B,hB⟩ := prefixBound a N
  obtain ⟨v,hv,hdiv,hdigits⟩ := largeMultiple (p*m) (max B 1) (Nat.mul_pos hp.pos (by omega))
  have hpv := Nat.dvd_trans (Nat.dvd_mul_right p m) hdiv
  have hmv := Nat.dvd_trans (Nat.dvd_mul_left m p) hdiv
  obtain ⟨n,hen⟩ := visitSmall v (by omega) hpv (hdigits d hd)
  refine ⟨n, by by_contra h; have := hB n (by omega); omega, ?_⟩
  rw [hen]
  exact ⟨gcd_gt_one hm hmv (Nat.dvd_refl m) (by omega), _,
    hdigits _ (Nat.mod_lt m (by decide)), unitsDigit (by omega)⟩

private def Admissible (x : Nat) (seen : List Nat) (m : Nat) : Prop :=
  1 < m ∧ m ∉ seen ∧ Related x m

private theorem listBound (seen : List Nat) : ∃ B, ∀ m ∈ seen, m ≤ B := by
  induction seen with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max x B, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with h | h
    · omega
    · have := hB m h
      omega

private theorem existsAdmissible (x : Nat) (hx : 1 < x) (seen : List Nat) :
    ∃ m, Admissible x seen m := by
  obtain ⟨B,hB⟩ := listBound seen
  obtain ⟨m,hm,hxD,hd⟩ := largeMultiple x (max B 1) (by omega)
  refine ⟨m,by omega,?_,?_⟩
  · intro h
    have := hB m h
    omega
  · exact ⟨gcd_gt_one hx (Nat.dvd_refl x) hxD (by omega), _,
      unitsDigit (by omega), hd _ (Nat.mod_lt x (by decide))⟩

private theorem existsMinimum (P : Nat → Prop) (hex : ∃ m, P m) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  obtain ⟨n,hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m,hmn,hm⟩ := h
      exact ih m hmn hm
    · refine ⟨n,hn,?_⟩
      intro m hm
      apply Classical.byContradiction
      intro hh
      exact h ⟨m, by omega, hm⟩

private noncomputable def next (x : Nat) (seen : List Nat) : Nat :=
  if hx : 1 < x
    then Classical.choose (existsMinimum _ (existsAdmissible x hx seen))
    else 2

private theorem next_spec (x : Nat) (seen : List Nat) (hx : 1 < x) :
    Admissible x seen (next x seen) ∧
      ∀ m, Admissible x seen m → next x seen ≤ m := by
  unfold next
  rw [dif_pos hx]
  exact Classical.choose_spec (existsMinimum _ (existsAdmissible x hx seen))

private noncomputable def state (seed : Nat) : Nat → Nat × List Nat
  | 0 => (seed, [seed])
  | k+1 =>
    let old := state seed k
    let v := next old.1 old.2
    (v, v :: old.2)

noncomputable def sequence (seed : Nat) (n : Nat) : Nat := (state seed n).1

private theorem positiveState {seed : Nat} (hs : 1 < seed) : ∀ k, 1 < sequence seed k := by
  intro k
  induction k with
  | zero => exact hs
  | succ k ih => exact (next_spec (state seed k).1 (state seed k).2 ih).1.1

private theorem memState (seed x k : Nat) :
    x ∈ (state seed k).2 ↔ ∃ i, i ≤ k ∧ sequence seed i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [state] at h
      exact ⟨0, by omega, h.symm⟩
    · rintro ⟨i,hi,he⟩
      have : i = 0 := by omega
      subst i
      simpa [sequence, state] using he.symm
  | succ k ih =>
    change x ∈ sequence seed (k+1) :: (state seed k).2 ↔
      ∃ i, i ≤ k+1 ∧ sequence seed i = x
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | ht
      · exact ⟨k+1, Nat.le_refl _, he.symm⟩
      · obtain ⟨i,hi,hx⟩ := ih.mp ht
        exact ⟨i, by omega, hx⟩
    · rintro ⟨i,hi,hx⟩
      apply List.mem_cons.mpr
      by_cases he : i = k+1
      · subst i
        exact Or.inl hx.symm
      · exact Or.inr (ih.mpr ⟨i, by omega, hx⟩)

theorem sequence_obeys_greedy {seed : Nat} (hs : 1 < seed) : Greedy seed (sequence seed) := by
  refine ⟨rfl, ?_⟩
  intro n
  have hnext := next_spec (state seed n).1 (state seed n).2 (positiveState hs n)
  change Eligible (sequence seed) n (next (state seed n).1 (state seed n).2) ∧
    ∀ m, Eligible (sequence seed) n m → next (state seed n).1 (state seed n).2 ≤ m
  have equivalent (m : Nat) :
      Eligible (sequence seed) n m ↔ Admissible (state seed n).1 (state seed n).2 m := by
    change (1 < m ∧ (∀ i ≤ n, sequence seed i ≠ m) ∧ Related (state seed n).1 m) ↔
      (1 < m ∧ m ∉ (state seed n).2 ∧ Related (state seed n).1 m)
    constructor
    · rintro ⟨hm,fresh,rel⟩
      refine ⟨hm, ?_, rel⟩
      intro member
      obtain ⟨i,hi,he⟩ := (memState seed m n).mp member
      exact fresh i hi he
    · rintro ⟨hm,fresh,rel⟩
      exact ⟨hm, fun i hi he => fresh ((memState seed m n).mpr ⟨i,hi,he⟩), rel⟩
  exact ⟨(equivalent _).mpr hnext.1, fun m hm => hnext.2 m ((equivalent m).mp hm)⟩

theorem canonical_permutation {seed : Nat} (hs : 1 < seed) :
    (∀ n, 1 < sequence seed n) ∧ Function.Injective (sequence seed) ∧
      ∀ m, 1 < m → ∃ n, sequence seed n = m :=
  permutation_of_greedy hs (sequence_obeys_greedy hs)



namespace A245281

noncomputable def a : Nat → Nat := sequence 2

theorem rule : Greedy 2 a := sequence_obeys_greedy (by decide)

theorem conjecture : (∀ n, 1 < a n) ∧ Function.Injective a ∧
    ∀ m, 1 < m → ∃ n, a n = m := canonical_permutation (by decide)

end A245281

namespace A342356

noncomputable def a : Nat → Nat
  | 0 => 1
  | n+1 => sequence 10 n

theorem rule : a 0 = 1 ∧ a 1 = 10 ∧ ∀ n, Eligible a (n+1) (a (n+2)) ∧
    ∀ m, Eligible a (n+1) m → a (n+2) ≤ m := by
  have htail : Greedy 10 (sequence 10) := sequence_obeys_greedy (by decide)
  refine ⟨rfl, rfl, fun n => ?_⟩
  have bridge (m : Nat) : Eligible a (n+1) m ↔ Eligible (sequence 10) n m := by
    constructor
    · rintro ⟨hpos,hfresh,hrel⟩
      exact ⟨hpos, fun i hi => hfresh (i+1) (by omega), hrel⟩
    · rintro ⟨hpos,hfresh,hrel⟩
      refine ⟨hpos, ?_, hrel⟩
      intro i hi
      cases i with
      | zero => exact fun h => (by change 1=m at h; omega)
      | succ i => exact hfresh i (by omega)
  exact ⟨(bridge _).mpr (htail.2 n).1, fun m hm => (htail.2 n).2 m ((bridge _).mp hm)⟩

theorem conjecture : (∀ n, 0 < a n) ∧ Function.Injective a ∧
    ∀ m, 0 < m → ∃ n, a n = m := by
  obtain ⟨hpos,hinj,hall⟩ := canonical_permutation (seed:=10) (by decide)
  refine ⟨?_,?_,?_⟩
  · intro n
    cases n with
    | zero => decide
    | succ n => exact Nat.lt_trans (by decide) (hpos n)
  · intro i j h
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j => have := hpos j; change 1=sequence 10 j at h; omega
    | succ i => cases j with
      | zero => have := hpos i; change sequence 10 i=1 at h; omega
      | succ j => exact congrArg Nat.succ (hinj h)
  · intro m hm
    by_cases h : m = 1
    · exact ⟨0, h.symm⟩
    · obtain ⟨n,hn⟩ := hall m (by omega)
      exact ⟨n+1,hn⟩

end A342356

end SharedDigitFactor

#print axioms SharedDigitFactor.A245281.conjecture
#print axioms SharedDigitFactor.A342356.conjecture
