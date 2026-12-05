import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch14 : List (List Nat) := [[5,3,2,1,1,1],[5,3,2,2],[5,3,2,2,1],[5,3,3],[5,3,3,1],[5,3,3,1,1],[5,3,3,2],[5,3,3,2,1],[5,3,3,3],[5,4],[5,4,1],[5,4,1,1]]
theorem shapeBatch14_ok : shapeBatch14.all certifyShape = true := by decide +kernel


def shapeBatch15 : List (List Nat) := [[5,4,1,1,1],[5,4,1,1,1,1],[5,4,2],[5,4,2,1],[5,4,2,1,1],[5,4,2,1,1,1],[5,4,2,2],[5,4,2,2,1],[5,4,3],[5,4,3,1],[5,4,3,1,1],[5,4,3,2]]
theorem shapeBatch15_ok : shapeBatch15.all certifyShape = true := by decide +kernel


def shapeBatch16 : List (List Nat) := [[5,4,4],[5,4,4,1],[5,5],[5,5,1],[5,5,1,1],[5,5,1,1,1],[5,5,1,1,1,1],[5,5,2],[5,5,2,1],[5,5,2,1,1],[5,5,2,2],[5,5,3]]
theorem shapeBatch16_ok : shapeBatch16.all certifyShape = true := by decide +kernel


def shapeBatch17 : List (List Nat) := [[5,5,3,1],[5,5,3,2],[5,5,4],[5,5,4,1],[5,5,5],[6],[6,1],[6,1,1],[6,1,1,1],[6,1,1,1,1],[6,1,1,1,1,1],[6,1,1,1,1,1,1]]
theorem shapeBatch17_ok : shapeBatch17.all certifyShape = true := by decide +kernel


def shapeBatch18 : List (List Nat) := [[6,2],[6,2,1],[6,2,1,1],[6,2,1,1,1],[6,2,1,1,1,1],[6,2,1,1,1,1,1],[6,2,2],[6,2,2,1],[6,2,2,1,1],[6,2,2,1,1,1],[6,2,2,2],[6,2,2,2,1]]
theorem shapeBatch18_ok : shapeBatch18.all certifyShape = true := by decide +kernel


def shapeBatch19 : List (List Nat) := [[6,3],[6,3,1],[6,3,1,1],[6,3,1,1,1],[6,3,1,1,1,1],[6,3,2],[6,3,2,1],[6,3,2,1,1],[6,3,2,1,1,1],[6,3,2,2],[6,3,2,2,1],[6,3,3]]
theorem shapeBatch19_ok : shapeBatch19.all certifyShape = true := by decide +kernel


def shapeBatch20 : List (List Nat) := [[6,3,3,1],[6,3,3,1,1],[6,3,3,2],[6,4],[6,4,1],[6,4,1,1],[6,4,1,1,1],[6,4,1,1,1,1],[6,4,2],[6,4,2,1],[6,4,2,1,1],[6,4,2,2]]
theorem shapeBatch20_ok : shapeBatch20.all certifyShape = true := by decide +kernel

end A402837Finite
