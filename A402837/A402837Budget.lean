import A402837Bounds
import Mathlib.Data.List.Sort

namespace A402837Bounds
open A402837Order A402837Finite

theorem insert_impl_eq (d : Nat) (es : List Nat) : insertDescending d es = insertExp d es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [insertDescending,insertExp]; split <;> simp_all

theorem sort_impl_eq (es : List Nat) : es.foldr insertDescending [] = es.foldr insertExp [] := by
  induction es with
  | nil => rfl
  | cons d es ih => simp only [List.foldr,ih,insert_impl_eq]

theorem cost_zero_list (ps es : List Nat) (hz : ∀ e ∈ es, e=0) : cost ps es = 1 := by
  induction es generalizing ps with
  | nil => cases ps <;> rfl
  | cons e es ih =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [cost, hz e (by simp), ih ps (fun e he => hz e (by simp [he]))]

theorem cost_erase_sorted_zeros (ps es : List Nat) (hs : es.Pairwise (· ≥ ·)) :
    cost ps (es.filter (0 < ·)) = cost ps es := by
  induction es generalizing ps with
  | nil => rfl
  | cons e es ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      by_cases he : 0 < e
      · simp [he, cost, ih ps (List.pairwise_cons.mp hs).2]
      · have he0 : e=0 := by omega
        have hz (x) (hx : x ∈ es) : x=0 := by have := (List.pairwise_cons.mp hs).1 x hx; omega
        have hf : es.filter (fun x => decide (0 < x)) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp [hz x hx])
        simp [he0, hf, cost, cost_zero_list ps es hz]

theorem key_le_compressed (us : List Nat) (hlen : us.length ≤ primes.length) :
    key us ≤ compressed us := by
  have hperm := ((sort_perm (us.filter (fun x => decide (0 < x))))).trans ((sort_perm us).filter _).symm
  have hsorted := sort_sorted us
  have heq := hperm.eq_of_pairwise' (sort_sorted _) (hsorted.filter _)
  unfold key compressed
  rw [sort_impl_eq, heq, implementation_same, implementation_same, cost_erase_sorted_zeros _ _ hsorted]
  exact rearrangement _ _ (by decide : primes.Pairwise (· ≤ ·)) hlen

#print axioms key_le_compressed
end A402837Bounds
