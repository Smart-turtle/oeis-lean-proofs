import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch56 : List (List Nat) := [[15,3,1,1],[15,3,2],[15,4],[15,4,1],[15,4,2],[15,5],[15,5,1],[15,6],[16],[16,1],[16,1,1],[16,1,1,1]]
theorem shapeBatch56_ok : shapeBatch56.all certifyShape = true := by decide +kernel


def shapeBatch57 : List (List Nat) := [[16,2],[16,2,1],[16,2,1,1],[16,2,2],[16,3],[16,3,1],[16,3,1,1],[16,3,2],[16,4],[16,4,1],[16,5],[16,6]]
theorem shapeBatch57_ok : shapeBatch57.all certifyShape = true := by decide +kernel


def shapeBatch58 : List (List Nat) := [[17],[17,1],[17,1,1],[17,1,1,1],[17,2],[17,2,1],[17,2,1,1],[17,2,2],[17,3],[17,3,1],[17,4],[17,4,1]]
theorem shapeBatch58_ok : shapeBatch58.all certifyShape = true := by decide +kernel


def shapeBatch59 : List (List Nat) := [[17,5],[18],[18,1],[18,1,1],[18,1,1,1],[18,2],[18,2,1],[18,2,2],[18,3],[18,3,1],[18,4],[18,5]]
theorem shapeBatch59_ok : shapeBatch59.all certifyShape = true := by decide +kernel


def shapeBatch60 : List (List Nat) := [[19],[19,1],[19,1,1],[19,1,1,1],[19,2],[19,2,1],[19,3],[19,4],[20],[20,1],[20,1,1],[20,2]]
theorem shapeBatch60_ok : shapeBatch60.all certifyShape = true := by decide +kernel


def shapeBatch61 : List (List Nat) := [[20,2,1],[20,3],[21],[21,1],[21,1,1],[21,2],[21,3],[22],[22,1],[22,1,1],[22,2],[23]]
theorem shapeBatch61_ok : shapeBatch61.all certifyShape = true := by decide +kernel


def shapeBatch62 : List (List Nat) := [[23,1],[24],[24,1],[25],[26]]
theorem shapeBatch62_ok : shapeBatch62.all certifyShape = true := by decide +kernel

end A402837Finite
