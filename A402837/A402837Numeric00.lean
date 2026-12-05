import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch00 : List (List Nat) := [[1],[1,1],[1,1,1],[1,1,1,1],[1,1,1,1,1],[1,1,1,1,1,1],[1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1],[2],[2,1],[2,1,1],[2,1,1,1]]
theorem shapeBatch00_ok : shapeBatch00.all certifyShape = true := by decide +kernel


def shapeBatch01 : List (List Nat) := [[2,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1,1],[2,2],[2,2,1],[2,2,1,1],[2,2,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1,1],[2,2,1,1,1,1,1,1],[2,2,2]]
theorem shapeBatch01_ok : shapeBatch01.all certifyShape = true := by decide +kernel


def shapeBatch02 : List (List Nat) := [[2,2,2,1],[2,2,2,1,1],[2,2,2,1,1,1],[2,2,2,1,1,1,1],[2,2,2,2],[2,2,2,2,1],[2,2,2,2,1,1],[2,2,2,2,2],[2,2,2,2,2,1],[3],[3,1],[3,1,1]]
theorem shapeBatch02_ok : shapeBatch02.all certifyShape = true := by decide +kernel


def shapeBatch03 : List (List Nat) := [[3,1,1,1],[3,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1,1],[3,1,1,1,1,1,1,1],[3,2],[3,2,1],[3,2,1,1],[3,2,1,1,1],[3,2,1,1,1,1],[3,2,1,1,1,1,1],[3,2,2]]
theorem shapeBatch03_ok : shapeBatch03.all certifyShape = true := by decide +kernel


def shapeBatch04 : List (List Nat) := [[3,2,2,1],[3,2,2,1,1],[3,2,2,1,1,1],[3,2,2,1,1,1,1],[3,2,2,2],[3,2,2,2,1],[3,2,2,2,1,1],[3,2,2,2,2],[3,3],[3,3,1],[3,3,1,1],[3,3,1,1,1]]
theorem shapeBatch04_ok : shapeBatch04.all certifyShape = true := by decide +kernel


def shapeBatch05 : List (List Nat) := [[3,3,1,1,1,1],[3,3,1,1,1,1,1],[3,3,2],[3,3,2,1],[3,3,2,1,1],[3,3,2,1,1,1],[3,3,2,2],[3,3,2,2,1],[3,3,2,2,1,1],[3,3,2,2,2],[3,3,3],[3,3,3,1]]
theorem shapeBatch05_ok : shapeBatch05.all certifyShape = true := by decide +kernel


def shapeBatch06 : List (List Nat) := [[3,3,3,1,1],[3,3,3,1,1,1],[3,3,3,2],[3,3,3,2,1],[3,3,3,3],[4],[4,1],[4,1,1],[4,1,1,1],[4,1,1,1,1],[4,1,1,1,1,1],[4,1,1,1,1,1,1]]
theorem shapeBatch06_ok : shapeBatch06.all certifyShape = true := by decide +kernel

end A402837Finite
