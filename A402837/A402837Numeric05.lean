import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch35 : List (List Nat) := [[9,1],[9,1,1],[9,1,1,1],[9,1,1,1,1],[9,1,1,1,1,1],[9,2],[9,2,1],[9,2,1,1],[9,2,1,1,1],[9,2,1,1,1,1],[9,2,2],[9,2,2,1]]
theorem shapeBatch35_ok : shapeBatch35.all certifyShape = true := by decide +kernel


def shapeBatch36 : List (List Nat) := [[9,2,2,1,1],[9,2,2,2],[9,2,2,2,1],[9,3],[9,3,1],[9,3,1,1],[9,3,1,1,1],[9,3,1,1,1,1],[9,3,2],[9,3,2,1],[9,3,2,1,1],[9,3,2,2]]
theorem shapeBatch36_ok : shapeBatch36.all certifyShape = true := by decide +kernel


def shapeBatch37 : List (List Nat) := [[9,3,3],[9,3,3,1],[9,4],[9,4,1],[9,4,1,1],[9,4,1,1,1],[9,4,2],[9,4,2,1],[9,4,2,2],[9,4,3],[9,4,3,1],[9,4,4]]
theorem shapeBatch37_ok : shapeBatch37.all certifyShape = true := by decide +kernel


def shapeBatch38 : List (List Nat) := [[9,5],[9,5,1],[9,5,1,1],[9,5,1,1,1],[9,5,2],[9,5,2,1],[9,5,3],[9,6],[9,6,1],[9,6,1,1],[9,6,2],[9,6,2,1]]
theorem shapeBatch38_ok : shapeBatch38.all certifyShape = true := by decide +kernel


def shapeBatch39 : List (List Nat) := [[9,6,3],[9,7],[9,7,1],[9,7,1,1],[9,7,2],[9,8],[9,8,1],[9,9],[9,9,1],[10],[10,1],[10,1,1]]
theorem shapeBatch39_ok : shapeBatch39.all certifyShape = true := by decide +kernel


def shapeBatch40 : List (List Nat) := [[10,1,1,1],[10,1,1,1,1],[10,1,1,1,1,1],[10,2],[10,2,1],[10,2,1,1],[10,2,1,1,1],[10,2,1,1,1,1],[10,2,2],[10,2,2,1],[10,2,2,1,1],[10,2,2,2]]
theorem shapeBatch40_ok : shapeBatch40.all certifyShape = true := by decide +kernel


def shapeBatch41 : List (List Nat) := [[10,3],[10,3,1],[10,3,1,1],[10,3,1,1,1],[10,3,2],[10,3,2,1],[10,3,2,1,1],[10,3,2,2],[10,3,3],[10,3,3,1],[10,4],[10,4,1]]
theorem shapeBatch41_ok : shapeBatch41.all certifyShape = true := by decide +kernel

end A402837Finite
