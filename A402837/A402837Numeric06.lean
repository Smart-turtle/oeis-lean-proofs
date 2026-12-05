import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch42 : List (List Nat) := [[10,4,1,1],[10,4,1,1,1],[10,4,2],[10,4,2,1],[10,4,3],[10,4,4],[10,5],[10,5,1],[10,5,1,1],[10,5,2],[10,5,2,1],[10,5,3]]
theorem shapeBatch42_ok : shapeBatch42.all certifyShape = true := by decide +kernel


def shapeBatch43 : List (List Nat) := [[10,6],[10,6,1],[10,6,1,1],[10,6,2],[10,7],[10,7,1],[10,7,2],[10,8],[10,8,1],[10,9],[10,10],[11]]
theorem shapeBatch43_ok : shapeBatch43.all certifyShape = true := by decide +kernel


def shapeBatch44 : List (List Nat) := [[11,1],[11,1,1],[11,1,1,1],[11,1,1,1,1],[11,1,1,1,1,1],[11,2],[11,2,1],[11,2,1,1],[11,2,1,1,1],[11,2,2],[11,2,2,1],[11,2,2,1,1]]
theorem shapeBatch44_ok : shapeBatch44.all certifyShape = true := by decide +kernel


def shapeBatch45 : List (List Nat) := [[11,2,2,2],[11,3],[11,3,1],[11,3,1,1],[11,3,1,1,1],[11,3,2],[11,3,2,1],[11,3,2,2],[11,3,3],[11,3,3,1],[11,4],[11,4,1]]
theorem shapeBatch45_ok : shapeBatch45.all certifyShape = true := by decide +kernel


def shapeBatch46 : List (List Nat) := [[11,4,1,1],[11,4,1,1,1],[11,4,2],[11,4,2,1],[11,4,3],[11,5],[11,5,1],[11,5,1,1],[11,5,2],[11,5,3],[11,6],[11,6,1]]
theorem shapeBatch46_ok : shapeBatch46.all certifyShape = true := by decide +kernel


def shapeBatch47 : List (List Nat) := [[11,6,1,1],[11,6,2],[11,7],[11,7,1],[11,8],[11,8,1],[11,9],[12],[12,1],[12,1,1],[12,1,1,1],[12,1,1,1,1]]
theorem shapeBatch47_ok : shapeBatch47.all certifyShape = true := by decide +kernel


def shapeBatch48 : List (List Nat) := [[12,1,1,1,1,1],[12,2],[12,2,1],[12,2,1,1],[12,2,1,1,1],[12,2,2],[12,2,2,1],[12,2,2,2],[12,3],[12,3,1],[12,3,1,1],[12,3,1,1,1]]
theorem shapeBatch48_ok : shapeBatch48.all certifyShape = true := by decide +kernel

end A402837Finite
