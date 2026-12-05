import A402837FiniteDefs
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

def shapeBatch49 : List (List Nat) := [[12,3,2],[12,3,2,1],[12,3,3],[12,4],[12,4,1],[12,4,1,1],[12,4,2],[12,4,2,1],[12,4,3],[12,5],[12,5,1],[12,5,1,1]]
theorem shapeBatch49_ok : shapeBatch49.all certifyShape = true := by decide +kernel


def shapeBatch50 : List (List Nat) := [[12,5,2],[12,6],[12,6,1],[12,7],[12,7,1],[12,8],[13],[13,1],[13,1,1],[13,1,1,1],[13,1,1,1,1],[13,2]]
theorem shapeBatch50_ok : shapeBatch50.all certifyShape = true := by decide +kernel


def shapeBatch51 : List (List Nat) := [[13,2,1],[13,2,1,1],[13,2,1,1,1],[13,2,2],[13,2,2,1],[13,3],[13,3,1],[13,3,1,1],[13,3,2],[13,3,2,1],[13,3,3],[13,4]]
theorem shapeBatch51_ok : shapeBatch51.all certifyShape = true := by decide +kernel


def shapeBatch52 : List (List Nat) := [[13,4,1],[13,4,1,1],[13,4,2],[13,5],[13,5,1],[13,5,1,1],[13,5,2],[13,6],[13,6,1],[13,7],[13,8],[14]]
theorem shapeBatch52_ok : shapeBatch52.all certifyShape = true := by decide +kernel


def shapeBatch53 : List (List Nat) := [[14,1],[14,1,1],[14,1,1,1],[14,1,1,1,1],[14,2],[14,2,1],[14,2,1,1],[14,2,1,1,1],[14,2,2],[14,2,2,1],[14,3],[14,3,1]]
theorem shapeBatch53_ok : shapeBatch53.all certifyShape = true := by decide +kernel


def shapeBatch54 : List (List Nat) := [[14,3,1,1],[14,3,2],[14,3,3],[14,4],[14,4,1],[14,4,1,1],[14,4,2],[14,5],[14,5,1],[14,6],[14,6,1],[14,7]]
theorem shapeBatch54_ok : shapeBatch54.all certifyShape = true := by decide +kernel


def shapeBatch55 : List (List Nat) := [[15],[15,1],[15,1,1],[15,1,1,1],[15,1,1,1,1],[15,2],[15,2,1],[15,2,1,1],[15,2,2],[15,2,2,1],[15,3],[15,3,1]]
theorem shapeBatch55_ok : shapeBatch55.all certifyShape = true := by decide +kernel

end A402837Finite
