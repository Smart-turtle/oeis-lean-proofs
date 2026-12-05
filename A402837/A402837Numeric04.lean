import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch28 : List (List Nat) := [[7,5,3],[7,5,3,1],[7,5,4],[7,6],[7,6,1],[7,6,1,1],[7,6,1,1,1],[7,6,2],[7,6,2,1],[7,6,3],[7,6,4],[7,7]]
theorem shapeBatch28_ok : shapeBatch28.all certifyShape = true := by decide +kernel


def shapeBatch29 : List (List Nat) := [[7,7,1],[7,7,1,1],[7,7,2],[7,7,2,1],[7,7,3],[8],[8,1],[8,1,1],[8,1,1,1],[8,1,1,1,1],[8,1,1,1,1,1],[8,1,1,1,1,1,1]]
theorem shapeBatch29_ok : shapeBatch29.all certifyShape = true := by decide +kernel


def shapeBatch30 : List (List Nat) := [[8,2],[8,2,1],[8,2,1,1],[8,2,1,1,1],[8,2,1,1,1,1],[8,2,2],[8,2,2,1],[8,2,2,1,1],[8,2,2,1,1,1],[8,2,2,2],[8,2,2,2,1],[8,3]]
theorem shapeBatch30_ok : shapeBatch30.all certifyShape = true := by decide +kernel


def shapeBatch31 : List (List Nat) := [[8,3,1],[8,3,1,1],[8,3,1,1,1],[8,3,1,1,1,1],[8,3,2],[8,3,2,1],[8,3,2,1,1],[8,3,2,2],[8,3,3],[8,3,3,1],[8,3,3,1,1],[8,3,3,2]]
theorem shapeBatch31_ok : shapeBatch31.all certifyShape = true := by decide +kernel


def shapeBatch32 : List (List Nat) := [[8,4],[8,4,1],[8,4,1,1],[8,4,1,1,1],[8,4,2],[8,4,2,1],[8,4,2,1,1],[8,4,2,2],[8,4,3],[8,4,3,1],[8,4,4],[8,5]]
theorem shapeBatch32_ok : shapeBatch32.all certifyShape = true := by decide +kernel


def shapeBatch33 : List (List Nat) := [[8,5,1],[8,5,1,1],[8,5,1,1,1],[8,5,2],[8,5,2,1],[8,5,3],[8,5,3,1],[8,5,4],[8,6],[8,6,1],[8,6,1,1],[8,6,2]]
theorem shapeBatch33_ok : shapeBatch33.all certifyShape = true := by decide +kernel


def shapeBatch34 : List (List Nat) := [[8,6,2,1],[8,6,3],[8,7],[8,7,1],[8,7,1,1],[8,7,2],[8,7,3],[8,8],[8,8,1],[8,8,1,1],[8,8,2],[9]]
theorem shapeBatch34_ok : shapeBatch34.all certifyShape = true := by decide +kernel

end A402837Finite
