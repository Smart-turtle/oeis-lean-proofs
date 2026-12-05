# Infinitely many terms of OEIS A397524

Let s(x) denote the sum of the ordinary decimal digits of a nonnegative integer x. Vincenzo Manto asks whether there are infinitely many positive integers n, not divisible by ten, for which the digit sums of the second, third and fourth powers coincide. [OEIS A397524](https://oeis.org/A397524)

Take T = 10²⁰ and A = 5T⁴ + 3T³ − 2T² + 6T + 2. For each integer k ≥ 324, put

$$n_k=A(10^k+1).$$

Every such number ends in 2. For each exponent r from 2 to 4, the binomial expansion gives

$$n_k^r=\sum_{i=0}^r inom ri A^r 10^{ki}.$$

Each coefficient is less than 10³²⁴. For example A < 6 · 10⁸⁰, and every coefficient is at most 6A⁴ < 7776 · 10³²⁰ < 10³²⁴. Thus the displayed expansion places the coefficients in separate k-digit blocks. Padding a block with leading zeros does not change its digit sum. Exact integer arithmetic gives the following block sums in order of increasing i.

| r | Digit sums of the blocks | Total |
|---|---|---|
| 2 | 421, 428, 421 | 1270 |
| 3 | 314, 321, 321, 314 | 1270 |
| 4 | 229, 277, 258, 277, 229 | 1270 |

This proves the equality for every k ≥ 324. The resulting integers increase strictly with k, so A397524 is infinite.

The Lean theorem `A397524.family` verifies the entire family, including the numerical table and final digit. The theorem `A397524.unbounded` gives a term beyond each prescribed natural bound. Its digit sum is defined from Mathlib's `Nat.digits 10`. Both proofs are in [A397524.lean](A397524.lean). The accompanying [Python check](check.py) reproduces the table independently.

To check the Lean source, use Lean 4.33.1 and a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the Mathlib checkout, run `lake env lean --trust=0 /absolute/path/to/A397524.lean`. To check the numerical coefficients alone, run `python check.py` from this directory.

AI-assisted answer prepared for Smart-turtle.

To rebuild from an empty proof directory, run `python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT` using Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and its pinned Lean 4.33.1 toolchain.
