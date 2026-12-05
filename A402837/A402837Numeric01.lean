import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch07 : List (List Nat) := [[4,2],[4,2,1],[4,2,1,1],[4,2,1,1,1],[4,2,1,1,1,1],[4,2,1,1,1,1,1],[4,2,2],[4,2,2,1],[4,2,2,1,1],[4,2,2,1,1,1],[4,2,2,1,1,1,1],[4,2,2,2]]
theorem shapeBatch07_ok : shapeBatch07.all certifyShape = true := by decide +kernel


def shapeBatch08 : List (List Nat) := [[4,2,2,2,1],[4,2,2,2,1,1],[4,2,2,2,2],[4,3],[4,3,1],[4,3,1,1],[4,3,1,1,1],[4,3,1,1,1,1],[4,3,1,1,1,1,1],[4,3,2],[4,3,2,1],[4,3,2,1,1]]
theorem shapeBatch08_ok : shapeBatch08.all certifyShape = true := by decide +kernel


def shapeBatch09 : List (List Nat) := [[4,3,2,1,1,1],[4,3,2,2],[4,3,2,2,1],[4,3,2,2,2],[4,3,3],[4,3,3,1],[4,3,3,1,1],[4,3,3,1,1,1],[4,3,3,2],[4,3,3,2,1],[4,3,3,3],[4,4]]
theorem shapeBatch09_ok : shapeBatch09.all certifyShape = true := by decide +kernel


def shapeBatch10 : List (List Nat) := [[4,4,1],[4,4,1,1],[4,4,1,1,1],[4,4,1,1,1,1],[4,4,2],[4,4,2,1],[4,4,2,1,1],[4,4,2,1,1,1],[4,4,2,2],[4,4,2,2,1],[4,4,3],[4,4,3,1]]
theorem shapeBatch10_ok : shapeBatch10.all certifyShape = true := by decide +kernel


def shapeBatch11 : List (List Nat) := [[4,4,3,1,1],[4,4,3,2],[4,4,3,3],[4,4,4],[4,4,4,1],[4,4,4,1,1],[4,4,4,2],[5],[5,1],[5,1,1],[5,1,1,1],[5,1,1,1,1]]
theorem shapeBatch11_ok : shapeBatch11.all certifyShape = true := by decide +kernel


def shapeBatch12 : List (List Nat) := [[5,1,1,1,1,1],[5,1,1,1,1,1,1],[5,2],[5,2,1],[5,2,1,1],[5,2,1,1,1],[5,2,1,1,1,1],[5,2,1,1,1,1,1],[5,2,2],[5,2,2,1],[5,2,2,1,1],[5,2,2,1,1,1]]
theorem shapeBatch12_ok : shapeBatch12.all certifyShape = true := by decide +kernel


def shapeBatch13 : List (List Nat) := [[5,2,2,2],[5,2,2,2,1],[5,2,2,2,1,1],[5,2,2,2,2],[5,3],[5,3,1],[5,3,1,1],[5,3,1,1,1],[5,3,1,1,1,1],[5,3,2],[5,3,2,1],[5,3,2,1,1]]
theorem shapeBatch13_ok : shapeBatch13.all certifyShape = true := by decide +kernel

end A402837Finite
