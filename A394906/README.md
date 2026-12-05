# The digit bound in OEIS A394906

For each \(n\ge2\), consider all finite decimal words representing \(n\) when the place values, from right to left, are \(2,3,5,7,\ldots\). Among the words of greatest ordinary decimal value, the two rightmost digits are at most 2, and all other digits are at most 1. [OEIS A394906](https://oeis.org/A394906) · [David Dewan's notes](https://oeis.org/A394906/a394906.pdf)

Use the shortened Bertrand interval: for every integer \(m\ge4\), some prime \(q\) satisfies \(m<q\le 2m-2\). This also follows from Ramanujan's bound \(\pi(x)-\pi(x/2)\ge2\) for \(x\ge11\), with the cases \(m=4,5\) checked directly. The Lean proof establishes the shortened interval by the binomial argument below. [Ramanujan's paper](https://ramanujan.sirinudi.org/Volumes/published/ram24.html)

First, every \(n\ge2\) has at least one representation with the prescribed digit bounds, even before maximizing. For \(2,\ldots,9\), use respectively \(1,10,2,100,20,1000,110,1001\). For \(n\ge10\), take \(m=\lfloor n/2\rfloor\) and choose \(q\) in the shortened Bertrand interval. Then \(2\le n-q<q\). By induction, \(n-q\) has a bounded-digit representation. It uses only primes smaller than \(q\), so inserting a digit 1 at \(q\) proves the assertion. The construction for \(n\ge10\) also gives a nonzero digit at a prime larger than \(n/2\).

Any nonzero digit in a representation of \(n\) is at a prime at most \(n\). Hence a maximum of the finitely many possible ordinary decimal values exists. In a maximizing word, suppose some digit exceeds its bound, and take the leftmost such position. Call its prime \(p\). Split the word there into a lower part, including the offending digit, and a higher part. Let \(v\) be the prime-place value of the lower part.

- If \(p=2\), then \(v\ge6\). The constructed representation of \(v\) uses a nonzero digit at a prime larger than 2.
- If \(p=3\), then \(v\ge9\). The constructed representation of \(v\) uses a nonzero digit at a prime larger than 3.
- If \(p\ge5\), then \(v\ge2p\). The constructed representation of \(v\) uses a nonzero digit at a prime larger than \(v/2\), hence larger than \(p\).

Replace the lower part with the constructed representation of \(v\) and add the original higher part. Their digits are at most 2 wherever both parts are nonzero, so each new digit is at most 4 and no carry is needed. The prime-place value remains \(n\). The replacement has a nonzero digit strictly to the left of every position in the removed part, so its ordinary decimal value is greater than that of the removed part. With the same higher part added to both, the new word therefore has greater decimal value. This contradicts maximality.

## The shortened prime interval in Lean

Suppose \(n\ge2048\) and \((n,2n-2]\) contains no prime. In the Erdős argument for \(\binom{2n}{n}\), the possible additional prime \(2n-1\) contributes at most \(2n\). With \(M=\lfloor\sqrt{2n}\rfloor\), primes up to \(M\) contribute at most \((2n)^M\). Primes above \(M\) and at most \(2n/3\) occur at most once and contribute at most \(4^{\lfloor2n/3\rfloor}\) by the primorial bound. No prime in \((2n/3,n]\) contributes.

For \(M\ge64\), \((M+1)^2\le2^{\lfloor M/4\rfloor}\). Check \(64\) through \(67\), then increase \(M\) by four at a time. This doubles the right-hand side and increases the left-hand side by a factor less than two. Taking \(E=\lfloor M/4\rfloor(M+2)\) gives \(3E\le M^2\le2n\). Thus

\[
n\binom{2n}{n}
\le n(2n)^{M+1}4^{\lfloor2n/3\rfloor}
\le 2^{E+2\lfloor2n/3\rfloor}
\le4^n,
\]

contradicting the strict central-binomial lower bound. For \(4\le n<2048\), use the chain \(4,5,7,11,19,31,59,113,223,443,883,1759,3511\). Every entry after 4 is prime and at most twice the preceding entry minus two. The first entry greater than \(n\) supplies a prime in the required interval. [Mathlib's Bertrand proof, which supplies the binomial estimates](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html)

The theorem `A394906.digit_conjecture` in [A394906Solution.lean](A394906Solution.lean) gives both existence and the bound for every maximizing word. Run `python check.py` for an independent finite calculation of the maxima through 3000.

AI-assisted answer prepared for Smart-turtle.

To rebuild from an empty proof directory, run `python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT` using Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and its pinned Lean 4.33.1 toolchain.
