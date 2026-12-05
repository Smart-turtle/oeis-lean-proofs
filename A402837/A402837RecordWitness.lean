import A402837FiniteDefs

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace A402837Finite

def SearchTree.leaves {α : Type} : SearchTree α → List α
  | .leaf v => [v]
  | .fork _ left right => left.leaves ++ right.leaves

theorem SearchTree.find_mem_leaves {α : Type} (n : Nat) (tree : SearchTree α) :
    tree.find n ∈ tree.leaves := by
  induction tree with
  | leaf v => simp [SearchTree.find, SearchTree.leaves]
  | fork pivot left right ihl ihr =>
    simp only [SearchTree.find, SearchTree.leaves]
    split
    · exact List.mem_append.mpr (Or.inl ihl)
    · exact List.mem_append.mpr (Or.inr ihr)

private def suitableRecord (es : List Nat) : Bool :=
  decide (es.Pairwise (· ≥ ·)) &&
    (es.all (0 < ·) && decide (es.length ≤ 9))

private theorem previousRecordTable_suitable :
    previousRecordTable.leaves.all suitableRecord = true := by
  decide +kernel

theorem previousRecord_spec (n : Nat) :
    (previousRecord n).Pairwise (· ≥ ·) ∧
      (∀ e ∈ previousRecord n, 0 < e) ∧ (previousRecord n).length ≤ 9 := by
  have h := List.all_eq_true.mp previousRecordTable_suitable (previousRecord n)
    (SearchTree.find_mem_leaves n previousRecordTable)
  simpa only [suitableRecord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h

theorem previousRecord_sorted (n : Nat) : (previousRecord n).Pairwise (· ≥ ·) :=
  (previousRecord_spec n).1

theorem previousRecord_pos (n : Nat) : ∀ e ∈ previousRecord n, 0 < e :=
  (previousRecord_spec n).2.1

theorem previousRecord_length (n : Nat) : (previousRecord n).length ≤ 9 :=
  (previousRecord_spec n).2.2

#print axioms previousRecord_spec

end A402837Finite
