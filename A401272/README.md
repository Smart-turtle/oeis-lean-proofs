# The least odd term of OEIS A401272

The least odd term is **118,965**, attained at **\(a(239)\)**. The sequence gives the least abundant integer that is a sum of a prescribed number of distinct abundant integers. [OEIS A401272](https://oeis.org/A401272)

Write \(P_r\) for the \(r\) least abundant integers and \(E_r\) for the \(r\) least even abundant integers. A set of \(r\) distinct abundant integers has sum at least \(\sum P_r\). In ascending order its \(i\)-th member is at least the \(i\)-th member of \(P_r\). The same argument applies when a prescribed value is omitted from the available integers.

The divisor-sum checks give

| List | Sum |
|---|---:|
| \(P_{238}\) | 117,971 |
| \(P_{239}\) | 118,943 |
| \(P_{240}\) | 119,921 |
| \(E_{239}\) | 118,976 |

The only odd abundant integer below 1,001 is 945. Replacing 968 in \(P_{239}\) by the abundant number 990 gives 239 distinct abundant summands of total 118,965. The total is abundant because \(118965=3\cdot5\cdot7\cdot11\cdot103\) and its divisor sum is \(239616>2\cdot118965\).

An admissible sum of 239 terms is at least 118,943, and all eleven odd integers in \([118943,118965)\) have divisor sum at most twice themselves. If such an admissible sum were even and its summands omitted 945, its sum would be at least 118,976. Indeed, \(E_{239}\) is the first list of 239 abundant integers after deleting 945, since its largest element is 978 and every other odd abundant integer is at least 1,001. If an even sum included 945, it would have at least one more odd summand. Removing this second odd summand leaves 238 distinct abundant integers and gives a lower bound of \(117971+1001=118972\). Hence \(a(239)=118965\).

For every \(1\le r\le238\), the finite certificate gives an even abundant sum \(W_r\) of \(r\) distinct abundant integers and checks that no odd integer in \([\sum P_r,W_r)\) is abundant. Each witness uses \(E_r\) itself or replaces one member of \(E_r\) by a different even abundant integer. The certificate checks each replacement, the abundance of the total, and the divisor-sum inequality for each odd integer in the interval. Since \(\sum P_r\le a(r)\le W_r\) and \(W_r\) is even, these terms are even. For \(r\ge240\), every admissible sum is at least \(\sum P_{240}=119921\). This proves the least-odd assertion over the whole sequence.

## Checking the proof

The Lean file [A401272Solution.lean](A401272Solution.lean) defines the sequence at every positive index and proves both the value at 239 and minimality among odd values over the entire sequence. A list of positive multiples of 12 supplies an admissible sum for every positive index.

With Lean 4.33.1 and a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake exe cache get` in that checkout. From this directory, run `python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT` for a clean kernel check, and `python check.py` for an independent calculation.

Bernard Schott posed the question. Ivan N. Ianakiev supplied the earlier upper bound 159075 at index 277. [OEIS entry and credits](https://oeis.org/A401272)

AI-assisted answer prepared for Smart-turtle.
