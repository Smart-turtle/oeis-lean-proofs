import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace A402898Family

/-- Two consecutive k-digit numbers, concatenated in decimal, form a pronic number. -/
def HasConcatenation (k : Nat) : Prop :=
  0 < k ∧ ∃ a r : Nat, 10^(k-1) ≤ a ∧ a+1 < 10^k ∧ r*(r+1) = a*10^k + (a+1)

private def firstHalf (x : Nat) := 400*x^4 + 1800*x^3 + 3025*x^2 + 2245*x + 619
private def root (x : Nat) := 800*x^4 + 3400*x^3 + 5400*x^2 + 3795*x + 995

/-- The polynomial witnesses written in the positive variable x+1. -/
private theorem witness (x : Nat) :
    160*(x+1)^4 ≤ firstHalf x ∧ firstHalf x+1 < 1600*(x+1)^4 ∧
    root x * (root x+1) = firstHalf x*(1600*(x+1)^4) + (firstHalf x+1) := by
  have lower : firstHalf x = 160*(x+1)^4 +
      (240*x^4 + 1160*x^3 + 2065*x^2 + 1605*x + 459) := by unfold firstHalf; ring
  have upper : 1600*(x+1)^4 = firstHalf x + 2 +
      (1200*x^4 + 4600*x^3 + 6575*x^2 + 4155*x + 979) := by unfold firstHalf; ring
  exact ⟨by omega, by omega, by unfold root firstHalf; ring⟩

/-- Every exponent congruent to 2 modulo 4 is a member of A402898. -/
theorem four_h_plus_two (h : Nat) : HasConcatenation (4*h+2) := by
  cases h with
  | zero => exact ⟨by decide,61,78,by decide,by decide,by decide⟩
  | succ h =>
    let x := 5 * 10^h - 1
    have hx : x+1 = 5*10^h := by
      dsimp [x]
      have hpos : 0 < (10:Nat)^h := Nat.pow_pos (by decide)
      omega
    have high : 10^(4*(h+1)+2) = 1600*(x+1)^4 := by
      rw [hx,show 4*(h+1)+2=h*4+6 by omega,pow_add,pow_mul]; ring
    have low : 10^(4*(h+1)+2-1) = 160*(x+1)^4 := by
      rw [hx,show 4*(h+1)+2-1=h*4+5 by omega,pow_add,pow_mul]; ring
    refine ⟨by omega,firstHalf x,root x,?_,?_,?_⟩
    · rw [low]; exact (witness x).1
    · rw [high]; exact (witness x).2.1
    · rw [high]; exact (witness x).2.2

theorem membership_358 : HasConcatenation 358 := four_h_plus_two 89

#print axioms four_h_plus_two
#print axioms membership_358
end A402898Family

