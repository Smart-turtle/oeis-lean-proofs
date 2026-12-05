import Lean

/-!
# OEIS A362861, Conjecture 2 and the first part of Conjecture 1(ii)

https://oeis.org/A362861

Verify with `lean +leanprover/lean4:v4.33.1 --trust=0 A362861.lean`.
The results are `A362861.conjecture_two` and `A362861.all_even_base_three_seven`.

Reserve blocks of sums with a common first power and distinct second powers.
A residue argument keeps these terms separate from two families of pairs,
whose differences are `k - 1` and `m - 1`. Euclid's algorithm produces
their greatest common divisor as a difference of two sums. Each allowed
term is two modulo this divisor, so another pair of sums can differ by two.
After dividing all terms by two, disjoint pairs give a long interval of
consecutive sums. Adding the reserved blocks extends it without bound.
-/

namespace A362743Growth

def Representable (allowed : Nat → Prop) (n : Nat) : Prop :=
  ∃ terms : List Nat, terms.Nodup ∧ (∀ x ∈ terms, allowed x) ∧ terms.sum = n

def Covers (allowed : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → Representable allowed n

theorem Representable.mono {A B : Nat → Prop} {n : Nat}
    (h : Representable A n) (sub : ∀ x, A x → B x) : Representable B n := by
  obtain ⟨l, hnodup, hterms, hsum⟩ := h
  exact ⟨l, hnodup, fun x hx => sub x (hterms x hx), hsum⟩

theorem Covers.mono {A B : Nat → Prop} {lo hi : Nat}
    (h : Covers A lo hi) (sub : ∀ x, A x → B x) : Covers B lo hi := by
  intro n hlo hhi
  exact (h n hlo hhi).mono sub

theorem extendOne {S : Nat → Prop} {b lo hi : Nat}
    (fresh : ¬ S b) (small : b ≤ hi + 1 - lo) (hinterval : lo ≤ hi)
    (h : Covers S lo hi) : Covers (fun v => S v ∨ v = b) lo (hi + b) := by
  intro n hlo hhi
  by_cases hn : n ≤ hi
  · exact (h n hlo hn).mono (fun _ hv => Or.inl hv)
  · obtain ⟨l, hnodup, hterms, hsum⟩ := h (n-b) (by omega) (by omega)
    refine ⟨b :: l, List.nodup_cons.mpr ⟨fun hb => fresh (hterms b hb), hnodup⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with self | tail
      · exact Or.inr self
      · exact Or.inl (hterms v tail)
    · rw [List.sum_cons, hsum]
      omega

theorem extendBlock {S : Nat → Prop} {lo hi : Nat} (xs : List Nat)
    (distinct : xs.Nodup) (fresh : ∀ x ∈ xs, ¬ S x)
    (small : ∀ x ∈ xs, x ≤ hi + 1 - lo) (hinterval : lo ≤ hi)
    (h : Covers S lo hi) : Covers (fun v => S v ∨ v ∈ xs) lo (hi + xs.sum) := by
  induction xs generalizing S hi with
  | nil => simpa using h
  | cons b tail ih =>
    obtain ⟨hb, hd⟩ := List.nodup_cons.mp distinct
    have headfresh := fresh b (List.mem_cons_self ..)
    have headsmall := small b (List.mem_cons_self ..)
    have step := extendOne headfresh headsmall hinterval h
    have nextfresh : ∀ x ∈ tail, ¬ (S x ∨ x = b) := by
      intro x hx hnew
      rcases hnew with hS | rfl
      · exact fresh x (List.mem_cons_of_mem _ hx) hS
      · exact hb hx
    have extended := ih hd nextfresh
      (fun x hx => by have := small x (List.mem_cons_of_mem _ hx); omega) (by omega) step
    rw [List.sum_cons, ← Nat.add_assoc]
    exact extended.mono (fun v hv => by
      rcases hv with (hS | hEq) | htail
      · exact Or.inl hS
      · exact Or.inr (List.mem_cons.mpr (Or.inl hEq))
      · exact Or.inr (List.mem_cons_of_mem _ htail))

def StageAllowed (seed : Nat → Prop) (block : Nat → List Nat) (i v : Nat) : Prop :=
  seed v ∨ ∃ j, j < i ∧ v ∈ block j

def rightEnd (start : Nat) (block : Nat → List Nat) : Nat → Nat
  | 0 => start
  | i+1 => rightEnd start block i + (block i).sum

private theorem rightEnd_ge (start : Nat) (block : Nat → List Nat) (i : Nat) :
    start ≤ rightEnd start block i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem cover_stages {seed : Nat → Prop} {block : Nat → List Nat} {lo hi : Nat}
    (ordered : lo ≤ hi) (initial : Covers seed lo hi)
    (distinct : ∀ i, (block i).Nodup)
    (fresh : ∀ i x, x ∈ block i → ¬ StageAllowed seed block i x)
    (small : ∀ i x, x ∈ block i → x ≤ rightEnd hi block i + 1 - lo) :
    ∀ i, Covers (StageAllowed seed block i) lo (rightEnd hi block i) := by
  intro i
  induction i with
  | zero => exact initial.mono (fun _ h => Or.inl h)
  | succ i ih =>
    have hlo := Nat.le_trans ordered (rightEnd_ge hi block i)
    have h := extendBlock (block i) (distinct i) (fresh i) (small i) hlo ih
    refine h.mono (fun v hv => ?_)
    rcases hv with (hs | ⟨j, hj, hm⟩) | hb
    · exact Or.inl hs
    · exact Or.inr ⟨j, by omega, hm⟩
    · exact Or.inr ⟨i, by omega, hb⟩

theorem eventually_representable {seed Good : Nat → Prop} {block : Nat → List Nat}
    {lo hi : Nat} (ordered : lo ≤ hi) (initial : Covers seed lo hi)
    (seed_good : ∀ v, seed v → Good v)
    (block_good : ∀ i v, v ∈ block i → Good v)
    (distinct : ∀ i, (block i).Nodup)
    (fresh : ∀ i x, x ∈ block i → ¬ StageAllowed seed block i x)
    (small : ∀ i x, x ∈ block i → x ≤ rightEnd hi block i + 1 - lo)
    (unbounded : ∀ n, ∃ i, n ≤ rightEnd hi block i) :
    ∀ n, lo ≤ n → Representable Good n := by
  intro n hlow
  obtain ⟨i, hi'⟩ := unbounded n
  have h := cover_stages ordered initial distinct fresh small i n hlow hi'
  exact h.mono fun v hv => hv.elim (seed_good v) (fun ⟨j, _, hj⟩ => block_good j v hj)

end A362743Growth


namespace A362743Growth

def powerBlock (k a₀ : Nat) (offsets : List Nat) (i : Nat) : List Nat :=
  offsets.map (fun c => k ^ (a₀+i) + c)

def Reserved (k a₀ : Nat) (offsets : List Nat) (v : Nat) : Prop :=
  ∃ i, v ∈ powerBlock k a₀ offsets i

private theorem sum_shift (v : Nat) (l : List Nat) :
    (l.map fun c => v + c).sum = l.length * v + l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, List.sum_cons]
    omega

private theorem pow_separate {k a₀ C j i : Nat} (hk : 2 ≤ k)
    (hC : C < k ^ a₀) (hj : j < i) : k ^ (a₀+j) + C < k ^ (a₀+i) := by
  have hk0 : 0 < k := by omega
  have hpower : k ^ a₀ ≤ k ^ (a₀+j) := Nat.pow_le_pow_right hk0 (by omega)
  have hmul := Nat.mul_le_mul_left (k ^ (a₀+j)) hk
  have hn : k ^ (a₀+j) * k ≤ k ^ (a₀+i) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right hk0 (by omega)
  rw [Nat.mul_comm _ 2, Nat.two_mul] at hmul
  omega

private theorem rightEnd_width {k a₀ lo hi C : Nat} (offsets : List Nat)
    (hk : 2 ≤ k) (hlen : offsets.length = k-1)
    (hwidth : lo + (k ^ a₀ + C) ≤ hi + 1) (i : Nat) :
    lo + (k ^ (a₀+i) + C) ≤ rightEnd hi (powerBlock k a₀ offsets) i + 1 := by
  induction i with
  | zero => simpa [rightEnd] using hwidth
  | succ i ih =>
    rw [rightEnd, powerBlock, sum_shift, hlen,
      show a₀ + (i + 1) = (a₀ + i) + 1 by omega, Nat.pow_succ]
    have hfactor : (k-1) * k ^ (a₀+i) + k ^ (a₀+i) = k ^ (a₀+i) * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mul_comm]
    omega

private theorem power_ge_index {k a₀ : Nat} (hk : 2 ≤ k) (i : Nat) :
    i < k ^ (a₀+i) := by
  have hk0 : 0 < k := by omega
  induction i with
  | zero => simpa using Nat.pow_pos hk0 (n := a₀)
  | succ i ih =>
    rw [show a₀ + (i + 1) = (a₀ + i) + 1 by omega, Nat.pow_succ]
    have hm := Nat.mul_le_mul_left (k ^ (a₀+i)) hk
    rw [Nat.mul_comm _ 2, Nat.two_mul] at hm
    omega

end A362743Growth

namespace A362743Seed

def Valid (allowed : Nat → Prop) (bound : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, bound < x ∧ allowed x

def Gap (allowed : Nat → Prop) (difference : Nat) : Prop :=
  ∀ bound, ∃ lower upper : List Nat,
    Valid allowed bound lower ∧ Valid allowed bound upper ∧
      upper.sum = lower.sum + difference

private theorem member_le_sum {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have := ih h
      omega

private theorem valid_append {allowed : Nat → Prop} {bound cutoff : Nat}
    {xs ys : List Nat} (hx : Valid allowed bound xs) (hy : Valid allowed cutoff ys)
    (hbc : bound ≤ cutoff) (hcut : xs.sum ≤ cutoff) :
    Valid allowed bound (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨hx.1, hy.1, ?_⟩, ?_⟩
  · intro x hmem y hyMem
    have hxle := member_le_sum hmem
    have hygt := (hy.2 y hyMem).1
    omega
  · intro x hmem
    rcases List.mem_append.mp hmem with hin | hin
    · exact hx.2 x hin
    · obtain ⟨hgt, hok⟩ := hy.2 x hin
      exact ⟨by omega, hok⟩

private theorem gap_zero (allowed : Nat → Prop) : Gap allowed 0 := by
  intro bound
  exact ⟨[], [], by simp [Valid], by simp [Valid], by simp⟩

theorem gap_add {allowed : Nat → Prop} {a b : Nat} (ha : Gap allowed a)
    (hb : Gap allowed b) : Gap allowed (a + b) := by
  intro bound
  obtain ⟨xl, xu, hxl, hxu, hxd⟩ := ha bound
  let cutoff := bound + xl.sum + xu.sum
  obtain ⟨yl, yu, hyl, hyu, hyd⟩ := hb cutoff
  refine ⟨xl ++ yl, xu ++ yu, ?_, ?_, ?_⟩
  · apply valid_append hxl hyl <;> dsimp [cutoff] <;> omega
  · apply valid_append hxu hyu <;> dsimp [cutoff] <;> omega
  · simp only [List.sum_append]
    omega

theorem gap_sub {allowed : Nat → Prop} {a b : Nat} (hab : b ≤ a)
    (ha : Gap allowed a) (hb : Gap allowed b) : Gap allowed (a - b) := by
  intro bound
  obtain ⟨xl, xu, hxl, hxu, hxd⟩ := ha bound
  let cutoff := bound + xl.sum + xu.sum
  obtain ⟨yl, yu, hyl, hyu, hyd⟩ := hb cutoff
  refine ⟨xl ++ yu, xu ++ yl, ?_, ?_, ?_⟩
  · apply valid_append hxl hyu <;> dsimp [cutoff] <;> omega
  · apply valid_append hxu hyl <;> dsimp [cutoff] <;> omega
  · simp only [List.sum_append]
    omega

theorem gap_mod {allowed : Nat → Prop} {a b : Nat} (ha : Gap allowed a)
    (hb : Gap allowed b) : Gap allowed (a % b) := by
  by_cases hz : b = 0
  · simpa [hz] using ha
  · induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases h : b ≤ a
      · have heq := Nat.mod_eq_sub_mod h
        rw [heq]
        apply ih (a - b) (by omega)
        exact gap_sub h ha hb
      · have hlt : a < b := by omega
        simpa [Nat.mod_eq_of_lt hlt] using ha

theorem gap_gcd {allowed : Nat → Prop} {a b : Nat} (ha : Gap allowed a)
    (hb : Gap allowed b) : Gap allowed (a.gcd b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases hz : a = 0
    · simpa [hz] using hb
    · rw [Nat.gcd_rec]
      exact ih (b % a) (Nat.mod_lt b (by omega)) (gap_mod hb ha) ha

theorem gap_mul {allowed : Nat → Prop} {d : Nat} (h : Gap allowed d) (q : Nat) :
    Gap allowed (d * q) := by
  induction q with
  | zero => simpa using gap_zero allowed
  | succ q ih =>
    rw [Nat.mul_succ]
    exact gap_add ih h

private theorem intervalAbove {allowed : Nat → Prop} (gap : Gap allowed 1)
    (width bound : Nat) : ∃ lo, ∀ x, x ≤ width → ∃ xs : List Nat,
      Valid allowed bound xs ∧ xs.sum = lo + x := by
  induction width generalizing bound with
  | zero =>
    refine ⟨0, ?_⟩
    intro x hx
    have he : x = 0 := by omega
    subst x
    exact ⟨[], by simp [Valid], by simp⟩
  | succ width ih =>
    obtain ⟨yl, yu, hyl, hyu, hyd⟩ := gap bound
    let cutoff := bound + yl.sum + yu.sum
    obtain ⟨lo, hbase⟩ := ih cutoff
    refine ⟨yl.sum + lo, ?_⟩
    intro x hx
    by_cases h : x ≤ width
    · obtain ⟨xs, hvalid, hsum⟩ := hbase x h
      refine ⟨yl ++ xs, ?_, ?_⟩
      · exact valid_append hyl hvalid (by dsimp [cutoff]; omega) (by dsimp [cutoff]; omega)
      · rw [List.sum_append, hsum]
        omega
    · obtain ⟨xs, hvalid, hsum⟩ := hbase width (by omega)
      refine ⟨yu ++ xs, ?_, ?_⟩
      · exact valid_append hyu hvalid (by dsimp [cutoff]; omega) (by dsimp [cutoff]; omega)
      · rw [List.sum_append, hsum]
        omega

def PowerSum (k m x : Nat) : Prop := ∃ i j : Nat, x = k ^ i + m ^ j

private theorem gap_of_pairs {allowed : Nat → Prop} {d : Nat}
    (pairs : ∀ bound, ∃ x, bound < x ∧ allowed x ∧ allowed (x + d)) :
    Gap allowed d := by
  intro bound
  obtain ⟨x, hgt, hx, hxd⟩ := pairs bound
  have hgt' : bound < x + d := by omega
  exact ⟨[x], [x+d], by simp [Valid, hgt, hx], by simp [Valid, hgt', hxd], by simp⟩

private theorem pow_eq_one_add_multiple {base g : Nat} (hbase : 0 < base)
    (hdvd : g ∣ base - 1) (j : Nat) : ∃ q, base ^ j = 1 + g * q := by
  obtain ⟨delta, hd⟩ := hdvd
  have hbase' : base = 1+g*delta := by omega
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + base^j * delta, ?_⟩
    calc
      base^(j+1) = base^j * (1+g*delta) := by
        rw [Nat.pow_succ]
        exact congrArg (fun t => base^j*t) hbase'
      _ = base^j + g*(base^j*delta) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (base^j) g delta]
      _ = (1+g*q) + g*(base^j*delta) :=
        congrArg (fun t => t + g*(base^j*delta)) hq
      _ = 1 + g * (q+base^j*delta) := by rw [Nat.mul_add, Nat.add_assoc]

private theorem add_power_congruence {k m x : Nat} (hk : 1 < k) (hm : 1 < m)
    (hx : PowerSum k m x) : ∃ q, x = 2 + ((k-1).gcd (m-1)) * q := by
  obtain ⟨i, j, rfl⟩ := hx
  let g := (k-1).gcd (m-1)
  obtain ⟨u, hu⟩ := pow_eq_one_add_multiple (by omega : 0 < k)
    (show g ∣ k-1 from Nat.gcd_dvd_left _ _) i
  obtain ⟨v, hv⟩ := pow_eq_one_add_multiple (by omega : 0 < m)
    (show g ∣ m-1 from Nat.gcd_dvd_right _ _) j
  refine ⟨u+v, ?_⟩
  change k^i+m^j = 2+g*(u+v)
  rw [hu, hv, Nat.mul_add]
  omega

end A362743Seed

namespace A362861

open A362743Growth A362743Seed

private theorem nodupMap {f : Nat → Nat} {xs : List Nat} (hn : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hnew, htail⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htail (fun x hx y hy h =>
      hinj x (by simp [hx]) y (by simp [hy]) h)⟩
    intro hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact hnew (hinj x (by simp [hx]) a (by simp) he ▸ hx)

/-- There are arbitrarily large powers with idempotent residue. -/
private theorem idempotentPowers {m Q : Nat} (hm : 2 ≤ m) (hQ : 0 < Q) (bound : Nat) :
    ∃ j, bound < m^j ∧ let r := m^j % Q; r*r % Q = r := by
  let f (n : Nat) := m^n % Q
  have hrepeat : ∃ a b, a < b ∧ f a = f b := by
    apply Classical.byContradiction
    intro hn
    have hn' : ∀ x y, f x = f y → x = y := by
      intro x y h
      rcases Nat.lt_trichotomy x y with hlt | he | hgt
      · exact (hn ⟨x,y,hlt,h⟩).elim
      · exact he
      · exact (hn ⟨y,x,hgt,h.symm⟩).elim
    let l := (List.range (Q+1)).map f
    have hd : l.Nodup := nodupMap List.nodup_range (fun x _ y _ => hn' x y)
    have hs : l ⊆ List.range Q := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (Nat.mod_lt _ hQ)
    have hlen := hd.length_le_of_subset hs
    simp [l] at hlen
    omega
  obtain ⟨a,b,hab,he⟩ := hrepeat
  let d := b-a
  have hd : 0 < d := by dsimp [d]; omega
  have period (n : Nat) (ha : a ≤ n) : f (n+d) = f n := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ha
    have hbd : a+d=b := by dsimp [d]; omega
    change m^(a+l+d)%Q=m^(a+l)%Q
    rw [show a+l+d=b+l by omega, Nat.pow_add, Nat.pow_add]
    calc
      (m^b*m^l)%Q = ((m^b%Q)*(m^l%Q))%Q := Nat.mul_mod ..
      _ = ((m^a%Q)*(m^l%Q))%Q := congrArg (fun x => (x * (m^l%Q))%Q) he.symm
      _ = (m^a*m^l)%Q := (Nat.mul_mod ..).symm
  let j := d*(a+bound+1)
  have hj : a+bound+1 ≤ j := by
    have h := Nat.mul_le_mul_right (a+bound+1) (show 1 ≤ d by omega)
    simpa [j] using h
  have iterPeriod (l : Nat) : f (j+d*l) = f j := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]
  refine ⟨j, ?_, ?_⟩
  · have h := power_ge_index (a₀ := 0) hm j
    simp at h
    omega
  · have h := iterPeriod (a+bound+1)
    change m^(j+j)%Q=m^j%Q at h
    rwa [Nat.pow_add, Nat.mul_mod] at h

private theorem avoidResidue {Q P C r d : Nat} (hQ : C*C < Q) (hCQ : C < Q)
    (hd : d < P) (hId : r*r % Q = r) (hr : r < Q)
    {c : Nat} (hc : P < c) (hcC : c ≤ C) : (r+d)%Q ≠ c := by
  intro h
  have sumLT : r+d < Q := by
    apply Classical.byContradiction
    intro hnot
    have hn : Q ≤ r+d := by omega
    rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega : r+d-Q < Q)] at h
    omega
  rw [Nat.mod_eq_of_lt sumLT] at h
  have hrC : r ≤ C := by omega
  have hs := Nat.mul_le_mul hrC hrC
  rw [Nat.mod_eq_of_lt (by omega : r*r < Q)] at hId
  have ht := Nat.mul_le_mul_right r (show 2 ≤ r by omega)
  omega

private theorem oddPower {k : Nat} (h : k%2=1) (i : Nat) : k^i%2=1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.pow_succ, Nat.mul_mod, h, ih]

private theorem evenTerm {k m x : Nat} (hk : k%2=1) (hm : m%2=1)
    (hx : PowerSum k m x) : x%2=0 := by
  obtain ⟨i,j,rfl⟩ := hx
  rw [Nat.add_mod, oddPower hk, oddPower hm]

private theorem seedGap {allowed : Nat → Prop} {g : Nat} (hg : Gap allowed g)
    (supply : ∀ bound, ∃ x, bound < x ∧ allowed x ∧ ∃ q, x = 2 + g*q) :
    Gap allowed 2 := by
  intro bound
  obtain ⟨x,hx,ha,q,hq⟩ := supply bound
  obtain ⟨l,u,hl,hu,he⟩ := gap_mul hg q (bound+x)
  have hxs : Valid allowed bound [x] := by simp [Valid,hx,ha]
  have hu' : Valid allowed bound u :=
    ⟨hu.1, fun y hy => ⟨by have := (hu.2 y hy).1; omega, (hu.2 y hy).2⟩⟩
  refine ⟨u, [x] ++ l, hu', valid_append hxs hl (by omega) (by simp), ?_⟩
  simp at *
  omega

private theorem sumDouble (l : List Nat) : (l.map (fun x => 2*x)).sum = 2*l.sum := by
  induction l with
  | nil => decide
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem sumHalf {l : List Nat} (he : ∀ x ∈ l, x%2=0) :
    2*(l.map (·/2)).sum = l.sum := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have hx := he x (by simp)
    have htail := ih (fun y hy => he y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem normalizeGap {allowed : Nat → Prop} (he : ∀ x, allowed x → x%2=0)
    (h : Gap allowed 2) : Gap (fun x => allowed (2*x)) 1 := by
  intro bound
  obtain ⟨l,u,hl,hu,hs⟩ := h (2*bound)
  have norm {l : List Nat} (hv : Valid allowed (2*bound) l) :
      Valid (fun x => allowed (2*x)) bound (l.map (·/2)) := by
    have par (x : Nat) (hx : x ∈ l) := he x (hv.2 x hx).2
    refine ⟨nodupMap hv.1 (fun x hx y hy hxy => by
      have := par x hx; have := par y hy; omega), ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hb,hy'⟩ := hv.2 y hy
    have hex : 2*(y/2)=y := by have := par y hy; omega
    refine ⟨by omega, ?_⟩
    change allowed (2*(y/2))
    rwa [hex]
  refine ⟨l.map (·/2), u.map (·/2), norm hl, norm hu, ?_⟩
  have hl' := sumHalf (fun x hx => he x (hl.2 x hx).2)
  have hu' := sumHalf (fun x hx => he x (hu.2 x hx).2)
  omega

private theorem seedOfPairs {k m : Nat} (R : Nat → Prop) (hk : 1 < k) (hm : 1 < m)
    (hkodd : k%2=1) (hmodd : m%2=1)
    (vertical : ∀ B, ∃ i, B < k^i ∧ ¬ R (k^i+1) ∧ ¬ R (k^i+m))
    (horizontal : ∀ B, ∃ j, B < m^j ∧ ¬ R (m^j+1) ∧ ¬ R (m^j+k)) (width : Nat) :
    ∃ lo, Covers (fun x => PowerSum k m (2*x) ∧ ¬ R (2*x)) lo (lo+width) := by
  let S (x : Nat) := PowerSum k m x ∧ ¬ R x
  have ha : Gap S (k-1) := by
    apply gap_of_pairs
    intro B
    obtain ⟨j,hB,h₁,h₂⟩ := horizontal B
    refine ⟨m^j+1,by omega,⟨⟨0,j,by simp [Nat.add_comm]⟩,h₁⟩,?_⟩
    rw [show m^j+1+(k-1)=m^j+k by omega]
    exact ⟨⟨1,j,by simp [Nat.add_comm]⟩,h₂⟩
  have hb : Gap S (m-1) := by
    apply gap_of_pairs
    intro B
    obtain ⟨i,hB,h₁,h₂⟩ := vertical B
    refine ⟨k^i+1,by omega,⟨⟨i,0,by simp⟩,h₁⟩,?_⟩
    rw [show k^i+1+(m-1)=k^i+m by omega]
    exact ⟨⟨i,1,by simp⟩,h₂⟩
  have ht := seedGap (gap_gcd ha hb) (supply := by
    intro B
    obtain ⟨j,hB,h₁,_⟩ := horizontal B
    have hp : PowerSum k m (m^j+1) := ⟨0,j,by simp [Nat.add_comm]⟩
    exact ⟨_, by omega, ⟨hp,h₁⟩, add_power_congruence hk hm hp⟩)
  have hnorm := normalizeGap (fun _ hx => evenTerm hkodd hmodd hx.1) ht
  obtain ⟨lo, hlo⟩ := intervalAbove hnorm width 0
  refine ⟨lo, fun n hl hh => ?_⟩
  obtain ⟨xs,hv,hs⟩ := hlo (n-lo) (by omega)
  exact ⟨xs,hv.1,fun x hx => (hv.2 x hx).2,by omega⟩

private theorem powerParameters {k m : Nat} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ (start C : Nat) (offsets : List Nat), C < k^start ∧ offsets.Nodup ∧
      offsets.length = k-1 ∧ (∀ c ∈ offsets, c ≤ C ∧ ∃ b, c=m^b) ∧
      (∀ B, ∃ i, B < k^i ∧ ¬ Reserved k start offsets (k^i+1) ∧
        ¬ Reserved k start offsets (k^i+m)) ∧
      (∀ B, ∃ j, B < m^j ∧ ¬ Reserved k start offsets (m^j+1) ∧
        ¬ Reserved k start offsets (m^j+k)) := by
  let P := max k m + 1
  let C := m^(P+k)
  let J := C*C+C+1
  let Q := k^J
  let offsets := (List.range (k-1)).map (fun j => m^(P+j))
  have hP : P < C := by
    have h := power_ge_index (a₀ := 0) hm (P+k)
    simp at h
    exact Nat.lt_of_le_of_lt (by omega) h
  have hJC : C*C < Q ∧ C < Q := by
    have h := power_ge_index (a₀ := 0) hk J
    simp at h
    dsimp [Q,J] at *
    omega
  have offsets_ok : ∀ c ∈ offsets, P < c ∧ c ≤ C ∧ ∃ b, c=m^b := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi' := List.mem_range.mp hi
    have h := power_ge_index (a₀ := 0) hm (P+i)
    simp at h
    refine ⟨by omega, Nat.pow_le_pow_right (by omega) (by omega), ⟨P+i,rfl⟩⟩
  have hn : offsets.Nodup := nodupMap List.nodup_range (by
    intro x hx y hy h
    rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
    · have := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : P+x<P+y)
      omega
    · exact hxy
    · have := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : P+y<P+x)
      omega)
  have residue (x : Nat) (hx : Reserved k J offsets x) :
      ∃ c, P < c ∧ c ≤ C ∧ x%Q=c := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,hC,_⟩ := offsets_ok _ hc
    refine ⟨c,hp,hC,?_⟩
    change (k^(J+i)+c) % k^J = c
    rw [Nat.pow_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : c < Q)]
  have avoid {v d : Nat} (hd : d < P) (hr : (v%Q)*(v%Q)%Q=v%Q) : ¬ Reserved k J offsets (v+d) := by
    intro h
    obtain ⟨c,hpc,hcc,he⟩ := residue _ h
    have hQ : 0 < Q := by omega
    apply avoidResidue hJC.1 hJC.2 hd hr (Nat.mod_lt _ hQ) hpc hcc
    rwa [← Nat.mod_eq_of_lt (show d < Q by omega), ← Nat.add_mod]
  refine ⟨J,C,offsets,hJC.2,hn,by simp [offsets],fun c hc => (offsets_ok c hc).2,?_,?_⟩
  · intro B
    have hi := power_ge_index (a₀ := 0) hk (J+B)
    simp at hi
    have hmod : k^(J+B)%Q=0 := by simp [Q,Nat.pow_add]
    have hId : (k^(J+B)%Q)*(k^(J+B)%Q)%Q=k^(J+B)%Q := by simp [hmod]
    exact ⟨J+B,by omega,avoid (by dsimp [P]; omega) hId,
      avoid (by dsimp [P]; have := Nat.le_max_right k m; omega) hId⟩
  · intro B
    obtain ⟨j,hB,hId⟩ := idempotentPowers hm (Q:=Q) (by omega) B
    exact ⟨j,hB,avoid (by dsimp [P]; omega) hId,
      avoid (by dsimp [P]; have := Nat.le_max_left k m; omega) hId⟩

private theorem coverHalves {k m start C lo hi : Nat} {offsets : List Nat}
    (hk : 2 ≤ k) (hkodd : k%2=1) (hmodd : m%2=1) (hC : C < k^start)
    (hnd : offsets.Nodup) (hlen : offsets.length=k-1)
    (offset_ok : ∀ c ∈ offsets, c ≤ C ∧ ∃ b, c=m^b)
    (hlo : lo ≤ hi) (hwidth : 2*lo+(k^start+C) ≤ 2*hi+1)
    (initial : Covers (fun x => PowerSum k m (2*x) ∧
      ¬ Reserved k start offsets (2*x)) lo hi) :
    ∀ n, lo ≤ n → Representable (fun x => PowerSum k m (2*x)) n := by
  let raw := powerBlock k start offsets
  let block (i : Nat) := (raw i).map (·/2)
  have good {i v : Nat} (hv : v ∈ raw i) : PowerSum k m v := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,he⟩ := (offset_ok c hc).2
    exact ⟨start+i,b,by rw [he]⟩
  have liftMember {i x : Nat} (h : x ∈ block i) : 2*x ∈ raw i := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have hpar := evenTerm hkodd hmodd (good hv)
    rwa [show 2*(v/2)=v by omega]
  have rawNodup (i : Nat) : (raw i).Nodup :=
    nodupMap hnd (fun a _ b _ e => by omega)
  have rend (i : Nat) : 2*rightEnd hi block i = rightEnd (2*hi) raw i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hs := sumHalf (l := raw i) (fun _ hv => evenTerm hkodd hmodd (good hv))
      rw [rightEnd, rightEnd, Nat.mul_add, ih, hs]
  apply eventually_representable (block := block) hlo initial
  · exact fun _ h => h.1
  · exact fun _ _ h => good (liftMember h)
  · intro i
    apply nodupMap (rawNodup i)
    intro x hx y hy he
    have := evenTerm hkodd hmodd (good hx)
    have := evenTerm hkodd hmodd (good hy)
    omega
  · intro i x hx hprev
    have hraw := liftMember hx
    rcases hprev with hseed | ⟨j,hji,hj⟩
    · exact hseed.2 ⟨i,hraw⟩
    · obtain ⟨c,hc,hec⟩ := List.mem_map.mp (liftMember hj)
      obtain ⟨d,_,hed⟩ := List.mem_map.mp hraw
      have hcC := (offset_ok c hc).1
      have hsep := pow_separate hk hC hji
      omega
  · intro i x hx
    obtain ⟨c,hc,hec⟩ := List.mem_map.mp (liftMember hx)
    have hcC := (offset_ok c hc).1
    have hw := rightEnd_width offsets hk hlen hwidth i
    change 2*lo+(k^(start+i)+C) ≤ rightEnd (2*hi) raw i + 1 at hw
    rw [← rend i] at hw
    omega
  · intro n
    let i := 2*n+1
    refine ⟨i,?_⟩
    have hpow := power_ge_index (a₀ := start) hk i
    have hw := rightEnd_width offsets hk hlen hwidth i
    change 2*lo+(k^(start+i)+C) ≤ rightEnd (2*hi) raw i + 1 at hw
    rw [← rend i] at hw
    dsimp [i] at *
    omega

/-- Conjecture 2 in OEIS A362861 for all odd bases greater than one. -/
theorem conjecture_two (k m : Nat) (hk : 1 < k) (hm : 1 < m)
    (hkodd : k%2=1) (hmodd : m%2=1) :
    ∃ N, ∀ n, N ≤ n → n%2=0 → ∃ xs : List Nat,
      xs.Nodup ∧ (∀ x ∈ xs, ∃ a b : Nat, x=k^a+m^b) ∧ xs.sum=n := by
  obtain ⟨start,C,offsets,hC,hnd,hlen,hoff,hvertical,hhorizontal⟩ := powerParameters hk hm
  obtain ⟨lo,hlo⟩ := seedOfPairs (Reserved k start offsets) hk hm hkodd hmodd
    hvertical hhorizontal (k^start+C)
  have result := coverHalves hk hkodd hmodd hC hnd hlen hoff
    (by omega : lo ≤ lo+(k^start+C)) (by omega) hlo
  refine ⟨2*lo,fun n hn he => ?_⟩
  obtain ⟨l,hd,hgood,hs⟩ := result (n/2) (by omega)
  refine ⟨l.map (fun x => 2*x),nodupMap hd (fun _ _ _ _ h => by omega),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hgood y hy
  · rw [sumDouble,hs]
    omega

end A362861

#print axioms A362861.conjecture_two


namespace A362861

open A362743Growth A362743Seed

private theorem base37Seed : Covers (fun x => PowerSum 3 7 (2*x) ∧
    ¬ Reserved 3 3 [1,7] (2*x)) 0 20 := by
  have empty : Covers (fun _ => False) 0 0 := by
    intro n _ hn
    exact ⟨[], by simp, by simp, by simpa using (show n=0 by omega).symm⟩
  have c₁ := extendOne (b:=1) (by decide : ¬ False) (by decide) (by decide) empty
  have c₂ := extendOne (b:=2) (by decide : ¬ (False ∨ 2=1)) (by decide) (by decide) c₁
  have c₄ := extendOne (b:=4) (by decide : ¬ ((False ∨ 4=1) ∨ 4=2))
    (by decide) (by decide) c₂
  have c₅ := extendOne (b:=5) (by decide : ¬ (((False ∨ 5=1) ∨ 5=2) ∨ 5=4))
    (by decide) (by decide) c₄
  have c₈ := extendOne (b:=8) (by decide : ¬ ((((False ∨ 8=1) ∨ 8=2) ∨ 8=4) ∨ 8=5))
    (by decide) (by decide) c₅
  apply c₈.mono
  intro x hx
  change ((((False ∨ x=1) ∨ x=2) ∨ x=4) ∨ x=5) ∨ x=8 at hx
  have hbound : x ≤ 8 := by
    rcases hx with ((((h | rfl) | rfl) | rfl) | rfl) | rfl
    · exact h.elim
    all_goals decide
  refine ⟨?_, ?_⟩
  · rcases hx with ((((h | rfl) | rfl) | rfl) | rfl) | rfl
    · exact h.elim
    · exact ⟨0,0,by decide⟩
    · exact ⟨1,0,by decide⟩
    · exact ⟨0,1,by decide⟩
    · exact ⟨2,0,by decide⟩
    · exact ⟨2,1,by decide⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,_,hc⟩ := List.mem_map.mp hi
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ 3+i)
    change 27 ≤ 3^(3+i) at h
    omega

/-- The first sentence of Conjecture 1(ii) in OEIS A362861. -/
theorem all_even_base_three_seven (n : Nat) (he : n%2=0) : ∃ xs : List Nat,
    xs.Nodup ∧ (∀ x ∈ xs, ∃ a b : Nat, x=3^a+7^b) ∧ xs.sum=n := by
  have hoff : ∀ c ∈ ([1,7] : List Nat), c ≤ 7 ∧ ∃ b : Nat, c=7^b := by
    intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · exact ⟨by decide,0,by decide⟩
    · exact ⟨by decide,1,by decide⟩
  have result : ∀ m, 0 ≤ m → Representable (fun x => PowerSum 3 7 (2*x)) m :=
    coverHalves (k:=3) (m:=7) (start:=3) (C:=7) (lo:=0) (hi:=20) (offsets:=[1,7])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hoff
      (by decide) (by decide) base37Seed
  obtain ⟨l,hn,hgood,hs⟩ := result (n/2) (by omega)
  refine ⟨l.map (fun x => 2*x),nodupMap hn (fun _ _ _ _ h => by omega),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hgood y hy
  · rw [sumDouble,hs]
    omega

end A362861

#print axioms A362861.all_even_base_three_seven
