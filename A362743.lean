import Lean

/-!
# OEIS A362743, Conjecture 2

https://oeis.org/A362743

Verify with `lean +leanprover/lean4:v4.33.1 --trust=0 A362743.lean`.
The final theorem is `A362743.conjecture_two`.

After putting the even base first, reserve blocks of `k - 1` terms with
the same `k`-power and different `m`-powers. Their residues modulo a
power of two avoid the pairs used to realize differences `k - 1` and
`m - 1`. Euclid's algorithm gives their odd gcd `g`. Combining a
multiple of this gap with `(g + 1) / 2` additional terms, each congruent
to two modulo `g`, produces a pair of sums differing by one. Disjoint
pairs give an arbitrarily long interval of consecutive sums. Adding
the reserved blocks in order extends that interval without bound.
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

/-- A seed interval with sufficient width can be extended using fixed shifts of powers. -/
theorem growPowers {k a₀ C lo hi : Nat} {offsets : List Nat} {Good : Nat → Prop}
    (hk : 2 ≤ k) (ordered : lo ≤ hi) (hC : C < k ^ a₀)
    (offsets_distinct : offsets.Nodup) (hlen : offsets.length = k-1)
    (offset_bound : ∀ c ∈ offsets, c ≤ C)
    (eligible : ∀ i c, c ∈ offsets → Good (k ^ (a₀+i) + c))
    (hwidth : lo + (k ^ a₀ + C) ≤ hi + 1)
    (initial : Covers (fun v => Good v ∧ ¬ Reserved k a₀ offsets v) lo hi) :
    ∀ n, lo ≤ n → Representable Good n := by
  apply eventually_representable (block := powerBlock k a₀ offsets) ordered initial
  · exact fun _ h => h.1
  · intro i v hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact eligible i c hc
  · intro i
    unfold powerBlock
    generalize k ^ (a₀+i) = base
    clear hlen offset_bound eligible hwidth initial
    induction offsets with
    | nil => simp
    | cons x tail ih =>
      obtain ⟨hfresh, htail⟩ := List.nodup_cons.mp offsets_distinct
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htail⟩
      intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      have : y = x := by omega
      exact hfresh (this ▸ hy)
  · intro i v hm hprev
    rcases hprev with ⟨_, hn⟩ | ⟨j, hj, hjm⟩
    · exact hn ⟨i, hm⟩
    · obtain ⟨x, hx, ex⟩ := List.mem_map.mp hjm
      obtain ⟨y, _, ey⟩ := List.mem_map.mp hm
      have hxC := offset_bound x hx
      have hsep := pow_separate hk hC hj
      omega
  · intro i x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := offset_bound c hc
    have := rightEnd_width offsets hk hlen hwidth i
    omega
  · intro n
    refine ⟨n+1, ?_⟩
    have := power_ge_index (a₀ := a₀) hk (n+1)
    have := rightEnd_width offsets hk hlen hwidth (n+1)
    omega

end A362743Growth


namespace A362743Growth

theorem twoPow_dvd_evenPow {k J a : Nat} (heven : 2 ∣ k) (hJa : J ≤ a) :
    2 ^ J ∣ k ^ a := by
  have hleft : 2 ^ J ∣ k ^ J := by
    rcases heven with ⟨x, rfl⟩
    rw [Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  have hright : k ^ J ∣ k ^ a := by
    have he : a = J + (a-J) := by omega
    calc
      _ ∣ k ^ J * k ^ (a-J) := Nat.dvd_mul_right _ _
      _ = _ := by rw [← Nat.pow_add, ← he]
  exact Nat.dvd_trans hleft hright

private theorem pow_two_succ (J : Nat) : 2 ^ (J + 1) = 2 * 2 ^ J := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem square_lifts (A x : Nat) (h : x % (2*A) = 1) :
    x*x % (4*A) = 1 := by
  by_cases hA : A = 0
  · subst A
    simp at h
    simp [h]
  have hx : x = (2*A) * (x / (2*A)) + 1 := by
    have z := Nat.mod_add_div x (2*A)
    rw [h] at z
    omega
  let q := x / (2*A)
  change x = (2*A)*q+1 at hx
  have hh : x*x = (4*A) * (A*q*q+q) + 1 := by
    rw [hx]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    grind
  rw [hh, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem oddPow_lift {m : Nat} (hodd : m % 2 = 1) (J : Nat) :
    (m ^ (2 ^ J)) % (2 ^ (J + 1)) = 1 := by
  induction J with
  | zero => simpa using hodd
  | succ J ih =>
    rw [pow_two_succ] at ih
    rw [show J + 1 + 1 = (J + 1) + 1 by omega, pow_two_succ (J+1), pow_two_succ J]
    rw [show 2 * (2 * 2^J) = 4*(2^J) by omega, Nat.mul_comm 2 (2^J), Nat.pow_mul]
    rw [show (2:Nat) = 1+1 by decide, Nat.pow_succ, Nat.pow_one]
    exact square_lifts (2^J) _ ih

private theorem residue_one_powers {x Q : Nat} (hQ : 1 < Q) (hx : x % Q = 1) :
    ∀ n, (x^n) % Q = 1 := by
  intro n
  induction n with
  | zero => exact Nat.mod_eq_of_lt hQ
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hx, Nat.mul_one]
    exact Nat.mod_eq_of_lt hQ

theorem unbounded_small_residue {m J : Nat} (hm : 2 ≤ m) (hJ : 0 < J) (B : Nat) :
    ∃ b, B < m ^ b ∧ ((m ^ b) % (2 ^ J) = 0 ∨ (m ^ b) % (2 ^ J) = 1) := by
  by_cases hmEven : 2 ∣ m
  · refine ⟨B+J, ?_, Or.inl (Nat.dvd_iff_mod_eq_zero.mp (twoPow_dvd_evenPow hmEven (by omega)))⟩
    have h := power_ge_index (a₀ := 0) hm (B+J)
    simp at h
    omega
  · have hodd : m % 2 = 1 := by
      have absurd : m % 2 ≠ 0 := fun h => hmEven (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    let d := 2 ^ (J-1)
    have hd : 0 < d := Nat.pow_pos (by decide)
    have hQ : 1 < 2 ^ J := by
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ J))
    have hmod := oddPow_lift hodd (J-1)
    rw [show J-1+1 = J by omega] at hmod
    refine ⟨d*(B+1), ?_, Or.inr ?_⟩
    · have h := power_ge_index (a₀ := 0) hm (d*(B+1))
      simp at h
      have hle := Nat.mul_le_mul_right (B+1) (show 1 ≤ d by omega)
      rw [Nat.one_mul] at hle
      omega
    · rw [Nat.pow_mul]
      exact residue_one_powers hQ hmod _

theorem findParameters {k m : Nat} (hk : 2 ≤ k) (hm : 2 ≤ m) (hkEven : k % 2 = 0) :
    ∃ (a₀ C Q : Nat) (offsets : List Nat),
      C < k ^ a₀ ∧ offsets.Nodup ∧ offsets.length = k-1 ∧
      (∀ c ∈ offsets, c ≤ C ∧ ∃ j, c = m^j) ∧
      max (k+1) m < Q ∧
      (∀ x, Reserved k a₀ offsets x → max (k+1) m < x%Q) ∧
      (∀ B, ∃ a, B < k^a ∧ (k^a)%Q=0) ∧
      (∀ B, ∃ b, B < m^b ∧ ((m^b)%Q=0 ∨ (m^b)%Q=1)) := by
  let P := max (k+1) m
  let offsets := (List.range (k-1)).map (fun j => m^(P+j))
  let C := m^(P+k)
  let J := C+1
  let Q := 2^J
  let a₀ := J+C+1
  have hkm : 0 < m := by omega
  have hC : C < k ^ a₀ := by
    have h := power_ge_index (a₀ := 0) hk a₀
    have hCA : C ≤ a₀ := by dsimp [a₀, J]; omega
    exact Nat.lt_of_le_of_lt hCA (by simpa using h)
  have hCQ : C < Q := by
    have h := power_ge_index (a₀ := 0) (by decide : 2 ≤ 2) J
    simp at h
    dsimp [Q, J] at *
    omega
  have offsetSpec : ∀ c ∈ offsets, P < c ∧ c ≤ C ∧ ∃ j, c = m^j := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi' := List.mem_range.mp hi
    have h := power_ge_index (a₀ := 0) hm (P+i)
    simp at h
    refine ⟨by omega, Nat.pow_le_pow_right hkm (by omega), ⟨P+i,rfl⟩⟩
  have powerInjective : ∀ x y, m^(P+x) = m^(P+y) → x=y := by
    intro x y h
    by_cases hxy : x < y
    · have lt := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : P+x < P+y)
      omega
    · by_cases hyx : y < x
      · have lt := Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : P+y < P+x)
        omega
      · omega
  have mapNodup : ∀ l : List Nat, l.Nodup → (l.map fun j => m^(P+j)).Nodup := by
    intro l hd
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hmapped
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hmapped
      exact hn (powerInjective y x he ▸ hy)
  have hP : P < C := by
    have h := power_ge_index (a₀ := 0) hm (P+k)
    simp at h
    omega
  have hkD : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr hkEven
  refine ⟨a₀,C,Q,offsets,hC,mapNodup _ List.nodup_range,by simp [offsets],
    fun c hc => (offsetSpec c hc).2, by omega, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hm⟩ := hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hPc,hcC,_⟩ := offsetSpec c hc
    have hz : k^(a₀+i)%Q=0 := Nat.dvd_iff_mod_eq_zero.mp
      (twoPow_dvd_evenPow hkD (by dsimp [a₀,J]; omega))
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : c < Q)]
    exact hPc
  · intro B
    have h := power_ge_index (a₀ := 0) hk (B+J)
    simp at h
    exact ⟨B+J, by omega, Nat.dvd_iff_mod_eq_zero.mp (twoPow_dvd_evenPow hkD (by omega))⟩
  · exact unbounded_small_residue hm (by dsimp [J]; omega)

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

private theorem filler_list {allowed : Nat → Prop} {g : Nat}
    (supply : ∀ bound, ∃ x, bound < x ∧ allowed x ∧ ∃ q, x = 2 + g * q)
    (count bound : Nat) :
    ∃ xs : List Nat, ∃ q, Valid allowed bound xs ∧ xs.sum = 2 * count + g * q := by
  induction count with
  | zero => exact ⟨[], 0, by simp [Valid], by simp⟩
  | succ count ih =>
    obtain ⟨xs, q, hx, hsum⟩ := ih
    obtain ⟨y, hygt, hy, k, hyk⟩ := supply (bound + xs.sum)
    have hys : Valid allowed (bound + xs.sum) [y] := by
      simp [Valid, hygt, hy]
    refine ⟨xs ++ [y], q + k, valid_append hx hys (by omega) (by omega), ?_⟩
    rw [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hsum, hyk,
      Nat.mul_succ, Nat.mul_add]
    omega

theorem gap_one {allowed : Nat → Prop} {g : Nat} (hg : Gap allowed g) (odd : g % 2 = 1)
    (supply : ∀ bound, ∃ x, bound < x ∧ allowed x ∧ ∃ q, x = 2 + g * q) :
    Gap allowed 1 := by
  intro bound
  let count := (g + 1) / 2
  have hcount : 2 * count = g + 1 := by dsimp [count]; omega
  obtain ⟨xs, q, hxs, hs⟩ := filler_list supply count bound
  have hs' : xs.sum = g * (q + 1) + 1 := by rw [hs, hcount, Nat.mul_succ]; omega
  let cutoff := bound + xs.sum
  obtain ⟨yl, yu, hyl, hyu, hyd⟩ := gap_mul hg (q + 1) cutoff
  have hyu' : Valid allowed bound yu :=
    ⟨hyu.1, fun x hmem => ⟨by have := (hyu.2 x hmem).1; dsimp [cutoff] at this; omega,
      (hyu.2 x hmem).2⟩⟩
  refine ⟨yu, xs ++ yl, hyu', valid_append hxs hyl (by dsimp [cutoff]; omega)
    (by dsimp [cutoff]; omega), ?_⟩
  rw [List.sum_append, hs']
  omega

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

theorem long_interval {allowed : Nat → Prop} {a b : Nat}
    (ha : Gap allowed a) (hb : Gap allowed b) (odd : a.gcd b % 2 = 1)
    (supply : ∀ bound, ∃ x, bound < x ∧ allowed x ∧ ∃ q, x = 2 + (a.gcd b) * q)
    (width : Nat) :
    ∃ lo, ∀ n, lo ≤ n → n ≤ lo + width →
      ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, allowed x) ∧ xs.sum = n := by
  obtain ⟨lo, hlo⟩ := intervalAbove (gap_one (gap_gcd ha hb) odd supply) width 0
  refine ⟨lo, ?_⟩
  intro n hlow hhi
  obtain ⟨xs, hv, hs⟩ := hlo (n - lo) (by omega)
  exact ⟨xs, hv.1, fun x hx => (hv.2 x hx).2, by omega⟩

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

private theorem gcd_odd_of_even {k m : Nat} (hk : 1 < k) (hkEven : k%2=0) :
    ((k-1).gcd (m-1))%2 = 1 := by
  by_cases h : ((k-1).gcd (m-1))%2 = 0
  · have hTwo : 2 ∣ (k-1).gcd (m-1) := Nat.dvd_iff_mod_eq_zero.mpr h
    have hTwo' := Nat.dvd_trans hTwo (Nat.gcd_dvd_left (k-1) (m-1))
    have hd := Nat.dvd_iff_mod_eq_zero.mp hTwo'
    omega
  · omega

theorem power_seed {k m Q : Nat} (Reserved : Nat → Prop)
    (hk : 1 < k) (hm : 1 < m) (hkEven : k%2 = 0)
    (size : max (k+1) m < Q)
    (hres : ∀ x, Reserved x → max (k+1) m < x%Q)
    (kPowers : ∀ bound, ∃ i, bound < k^i ∧ k^i%Q = 0)
    (mPowers : ∀ bound, ∃ j, bound < m^j ∧ (m^j%Q = 0 ∨ m^j%Q = 1))
    (width : Nat) :
    ∃ lo, ∀ n, lo ≤ n → n ≤ lo + width →
      ∃ xs : List Nat, xs.Nodup ∧
        (∀ x ∈ xs, PowerSum k m x ∧ ¬ Reserved x) ∧ xs.sum = n := by
  let allowed (x : Nat) := PowerSum k m x ∧ ¬ Reserved x
  have lowResidue {v d : Nat} (hsmall : v%Q+d ≤ max (k+1) m) :
      ¬ Reserved (v+d) := by
    intro hv
    have hb := hres (v+d) hv
    have hdQ : d < Q := by omega
    have htQ : v%Q+d < Q := by omega
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdQ, Nat.mod_eq_of_lt htQ] at hb
    omega
  have horizontal (bound : Nat) :
      ∃ x, bound < x ∧ allowed x ∧ allowed (x + (k-1)) := by
    obtain ⟨j, hj, hmod⟩ := mPowers bound
    have hkMax := Nat.le_max_left (k+1) m
    have hmlo : allowed (m^j+1) := by
      refine ⟨⟨0, j, by simp [Nat.add_comm]⟩, lowResidue ?_⟩
      rcases hmod with h | h <;> rw [h] <;> omega
    have hmhi : allowed (m^j+k) := by
      refine ⟨⟨1, j, by simp [Nat.add_comm]⟩, lowResidue ?_⟩
      rcases hmod with h | h <;> rw [h] <;> omega
    exact ⟨m^j+1, by omega, hmlo, by
      rw [show m^j + 1 + (k-1) = m^j + k by omega]
      exact hmhi⟩
  have vertical (bound : Nat) :
      ∃ x, bound < x ∧ allowed x ∧ allowed (x + (m-1)) := by
    obtain ⟨i, hi, hmod⟩ := kPowers bound
    have hmMax := Nat.le_max_right (k+1) m
    have hklo : allowed (k^i+1) := by
      refine ⟨⟨i, 0, by simp⟩, lowResidue ?_⟩
      rw [hmod]
      omega
    have hkhi : allowed (k^i+m) := by
      refine ⟨⟨i, 1, by simp⟩, lowResidue ?_⟩
      rw [hmod]
      omega
    exact ⟨k^i+1, by omega, hklo, by
      rw [show k^i + 1 + (m-1) = k^i + m by omega]
      exact hkhi⟩
  have supply (bound : Nat) :
      ∃ x, bound < x ∧ allowed x ∧ ∃ q, x = 2 + ((k-1).gcd (m-1))*q := by
    obtain ⟨x, hgt, hx, _⟩ := horizontal bound
    exact ⟨x, hgt, hx, add_power_congruence hk hm hx.1⟩
  exact long_interval (gap_of_pairs horizontal) (gap_of_pairs vertical)
    (gcd_odd_of_even (m := m) hk hkEven) supply width

end A362743Seed



namespace A362743

open A362743Growth

private theorem even_first {k m : Nat} (hk : 1 < k) (hm : 1 < m)
    (hEven : k % 2 = 0) :
    ∃ N, ∀ n, N ≤ n → Representable (A362743Seed.PowerSum k m) n := by
  obtain ⟨a₀, C, Q, offsets, hC, hnd, hlen, hoff, hsize, hres, hkpow, hmpow⟩ :=
    findParameters hk hm hEven
  obtain ⟨lo, initial⟩ := A362743Seed.power_seed (Reserved k a₀ offsets)
    hk hm hEven hsize hres hkpow hmpow (k^a₀+C)
  refine ⟨lo, growPowers hk (by omega) hC hnd hlen ?_ ?_ (by omega) initial⟩
  · exact fun c h => (hoff c h).1
  · intro i c hc
    obtain ⟨j, rfl⟩ := (hoff c hc).2
    exact ⟨a₀+i, j, rfl⟩

/-- Conjecture 2 in OEIS A362743, for all bases greater than one with even product. -/
theorem conjecture_two (k m : Nat) (hk : 1 < k) (hm : 1 < m) (heven : (k*m)%2 = 0) :
    ∃ N, ∀ n, N ≤ n → ∃ xs : List Nat,
      xs.Nodup ∧ (∀ x ∈ xs, ∃ a b : Nat, x = k^a + m^b) ∧ xs.sum = n := by
  by_cases hke : k%2=0
  · exact even_first hk hm hke
  · have hme : m%2=0 := by
      rw [Nat.mul_mod] at heven
      have hk1 : k % 2 = 1 := by omega
      rw [hk1, Nat.one_mul, Nat.mod_mod] at heven
      exact heven
    obtain ⟨N, hN⟩ := even_first hm hk hme
    refine ⟨N, fun n hn => (hN n hn).mono (fun x hx => ?_)⟩
    obtain ⟨a, b, h⟩ := hx
    exact ⟨b, a, h.trans (Nat.add_comm ..)⟩

end A362743


#print axioms A362743.conjecture_two
