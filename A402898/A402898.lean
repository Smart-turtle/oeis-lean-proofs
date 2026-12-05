import Std

/-! A quadratic-residue identity for OEIS A402898, and its 716-digit witness. -/

namespace A402898

set_option exponentiation.threshold 400

def squareRoot (h : Nat) : Nat :=
  let s := 10 ^ h
  (10 * s ^ 2 - 1) * (5 * s)

private theorem algebraic_certificate (s : Nat) (hs : 0 < s) :
    ((10 * s ^ 2 - 1) * (5 * s)) ^ 2 = (100 * s ^ 4 + 1) * (25 * s ^ 2 - 5) + 5 := by
  have hs1 : 0 < s ^ 2 := Nat.pow_pos hs
  have e₁ : 10 * s ^ 2 - 1 + 1 = 10 * s ^ 2 := by omega
  have e₂ : 25 * s ^ 2 - 5 + 5 = 25 * s ^ 2 := by omega
  have p₁ : ((10 * s ^ 2 - 1 : Nat) : Int) = 10 * (s : Int) ^ 2 - 1 := by
    have e := congrArg (fun n : Nat => (n : Int)) e₁
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at e
    omega
  have p₂ : ((25 * s ^ 2 - 5 : Nat) : Int) = 25 * (s : Int) ^ 2 - 5 := by
    have e := congrArg (fun n : Nat => (n : Int)) e₂
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at e
    omega
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, p₁, p₂]
  grind

theorem square_root_mod (h : Nat) :
    squareRoot h ^ 2 % (10 ^ (4 * h + 2) + 1) = 5 := by
  have hpow : 10 ^ (4 * h + 2) = 100 * (10 ^ h) ^ 4 := by
    rw [show 4 * h + 2 = 2 + h * 4 by omega, Nat.pow_add, Nat.pow_mul]
  have hmod : 5 < 100 * (10 ^ h) ^ 4 + 1 := by
    have hp : 0 < (10 ^ h : Nat) ^ 4 := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  rw [hpow, squareRoot, algebraic_certificate _ (Nat.pow_pos (by decide)),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]

theorem square_root_at_358 :
    ∃ r : Nat, r ^ 2 % (10 ^ (358 : Nat) + 1) = 5 :=
  ⟨squareRoot 89, square_root_mod 89⟩

def oblongIndex358 : Nat := (10 ^ (358 : Nat) + squareRoot 89) / 2
def leftHalf358 : Nat := (oblongIndex358 * (oblongIndex358 + 1) - 1) / (10 ^ (358 : Nat) + 1)

/-- Both halves have 358 digits, and the two consecutive halves concatenate to an oblong. -/
theorem oblong_at_358 :
    ∃ r a : Nat, 10 ^ (357 : Nat) ≤ a ∧ a + 1 < 10 ^ (358 : Nat) ∧
      r * (r + 1) = a * 10 ^ (358 : Nat) + (a + 1) := by
  refine ⟨oblongIndex358, leftHalf358, ?_⟩
  decide +kernel

#print axioms square_root_mod
#print axioms oblong_at_358

end A402898
