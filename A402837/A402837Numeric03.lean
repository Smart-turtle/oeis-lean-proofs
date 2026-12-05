import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch21 : List (List Nat) := [[6,4,2,2,1],[6,4,3],[6,4,3,1],[6,4,3,1,1],[6,4,3,2],[6,4,4],[6,4,4,1],[6,5],[6,5,1],[6,5,1,1],[6,5,1,1,1],[6,5,2]]
theorem shapeBatch21_ok : shapeBatch21.all certifyShape = true := by decide +kernel


def shapeBatch22 : List (List Nat) := [[6,5,2,1],[6,5,2,1,1],[6,5,2,2],[6,5,3],[6,5,3,1],[6,5,4],[6,5,4,1],[6,5,5],[6,6],[6,6,1],[6,6,1,1],[6,6,1,1,1]]
theorem shapeBatch22_ok : shapeBatch22.all certifyShape = true := by decide +kernel


def shapeBatch23 : List (List Nat) := [[6,6,2],[6,6,2,1],[6,6,2,2],[6,6,3],[6,6,3,1],[6,6,4],[7],[7,1],[7,1,1],[7,1,1,1],[7,1,1,1,1],[7,1,1,1,1,1]]
theorem shapeBatch23_ok : shapeBatch23.all certifyShape = true := by decide +kernel


def shapeBatch24 : List (List Nat) := [[7,1,1,1,1,1,1],[7,2],[7,2,1],[7,2,1,1],[7,2,1,1,1],[7,2,1,1,1,1],[7,2,2],[7,2,2,1],[7,2,2,1,1],[7,2,2,1,1,1],[7,2,2,2],[7,2,2,2,1]]
theorem shapeBatch24_ok : shapeBatch24.all certifyShape = true := by decide +kernel


def shapeBatch25 : List (List Nat) := [[7,3],[7,3,1],[7,3,1,1],[7,3,1,1,1],[7,3,1,1,1,1],[7,3,2],[7,3,2,1],[7,3,2,1,1],[7,3,2,2],[7,3,2,2,1],[7,3,3],[7,3,3,1]]
theorem shapeBatch25_ok : shapeBatch25.all certifyShape = true := by decide +kernel


def shapeBatch26 : List (List Nat) := [[7,3,3,1,1],[7,3,3,2],[7,4],[7,4,1],[7,4,1,1],[7,4,1,1,1],[7,4,1,1,1,1],[7,4,2],[7,4,2,1],[7,4,2,1,1],[7,4,2,2],[7,4,3]]
theorem shapeBatch26_ok : shapeBatch26.all certifyShape = true := by decide +kernel


def shapeBatch27 : List (List Nat) := [[7,4,3,1],[7,4,3,2],[7,4,4],[7,4,4,1],[7,5],[7,5,1],[7,5,1,1],[7,5,1,1,1],[7,5,2],[7,5,2,1],[7,5,2,1,1],[7,5,2,2]]
theorem shapeBatch27_ok : shapeBatch27.all certifyShape = true := by decide +kernel

end A402837Finite
