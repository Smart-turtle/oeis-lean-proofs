# The next common term of A402837 and A080259

The first common term after 4,032 is **70,761,600**. Its prime factorization is $2^7 3^5 5^2 7\cdot13$, so its radical omits 11 and it belongs to A080259. It has 525,030 unordered factorizations including the single-factor factorization, or 525,029 proper factorizations. It ties the earlier record at 59,875,200. [A402837](https://oeis.org/A402837), [A080259](https://oeis.org/A080259)

For a positive integer $n$, let $F(n)$ count unordered factorizations into factors greater than 1, including the one-factor factorization for $n>1$ and the empty factorization for $n=1$. A402837 includes 1 by convention. For $n>1$, its record condition using proper factorizations is equivalent to the record condition using $F(n)$. For predecessors greater than 1 both counts differ by 1, and $F(1)=1\le F(n)$.

For an exponent vector $E$, let $C(E)$ count multisets of nonzero nonnegative integer vectors whose sum is $E$, including the empty multiset for the zero vector. Unique factorization identifies these multisets with the factorizations counted by $F(n)$ when $E$ lists the positive prime exponents of $n$. Thus $C(E)$ is invariant under permutations of the coordinates and padding with zeros.

Let $e_1\ge\cdots\ge e_t>0$ be the sorted exponents and let $p_i$ be the $i$-th prime. Define

$$
H(E)=\prod_{i=1}^{t}p_i^{e_i},\qquad
G(E)=p_{t+1}^{e_t}\prod_{i=1}^{t-1}p_i^{e_i}.
$$

Among integers with exponents $E$, the minimum is $H(E)$. Indeed, for primes $a<b$ and exponents $x<y$, the product cannot increase on replacing $a^x b^y$ with $a^y b^x$, since $a^{y-x}\le b^{y-x}$. The $i$-th smallest prime factor of an integer is at least $p_i$. If its radical is nonprimorial, then additionally its largest prime factor is at least $p_{t+1}$. The minimum under this constraint is $G(E)$, attained by replacing the final prime with $p_{t+1}$.

Put $B=70{,}761{,}600$. An integer at most $B$ therefore yields a sorted vector with $H(E)\le B$. Such vectors have at most eight coordinates since the product of the first nine primes is 223,092,870, and $e_1\le26$ since $2^{27}>B$. Enumerating each next exponent from 1 to the preceding exponent and stopping when the running product exceeds $B$ gives 749 vectors.

The count table can be checked by the finite recurrence

$$
\lvert E\rvert_1 C(E)=
\sum_{0<B'\le E} C(E-B')\sum_{d\mid\gcd(B')} \lvert B'\rvert_1/d,
\qquad C(0)=1,
$$

where the vector inequalities are coordinatewise and $0<B'$ means that $B'$ is nonzero. Every partition of $E$ contributes total weight $\lvert E\rvert_1$, the sum of all its part weights. For a fixed nonzero part $v$, its multiplicity is the number of positive integers $d$ such that at least $d$ copies of $v$ occur. Removing $d$ copies gives a bijection with the partitions of $E-dv$. Grouping the resulting contributions of weight $\lvert v\rvert_1$ by $B'=dv$ gives the recurrence. Each count on the right has smaller total weight, so the base case and recurrence determine all counts. The compressed integer for a residual vector is at most $H(E)$, since decreasing the exponents on the original primes decreases the product and compressing can only decrease it further.

The finite check gives the following facts.

1. $C(E)\le525030$ for every $H(E)\le B$, and $C(7,5,2,1,1)=525030$.
2. If $4032<G(E)<B$, an explicitly enumerated exponent vector $W$ has $H(W)<G(E)$ and $C(W)>C(E)$. Thus such an exponent shape cannot give a weak record at any nonprimorial radical.
3. If $G(E)\le4032$, either $C(E)<289$, the count at 2,880, or $E=(6,2,1)$.

For the exceptional shape $E=(6,2,1)$, the count is 289, while $F(4320)=382$. A nonprimorial radical here requires three distinct primes, of which the largest is at least 7. A largest prime of at least 11 gives a lower bound of $2^6\cdot3^2\cdot11=6336$. If the largest is 7 and the middle prime is at least 5, the lower bound is $2^6\cdot5^2\cdot7=11200$. The only remaining support is $\{2,3,7\}$. Its six exponent assignments give minimum 4,032 and second-smallest value 9,408. Thus this exceptional shape cannot produce a common term in the open interval between 4,032 and $B$ either.

## Reproducing the result

Michael De Vlieger posed this specific question in the OEIS comments on November 30, 2026. The strict-record counts used for cross-checking also appear in Table I of Canfield, Erdős and Pomerance (1983). The minimality argument here covers ties as required by A402837. [OEIS history](https://oeis.org/history?seq=A402837) · [Table I](https://www.renyi.hu/~p_erdos/1983-11.pdf#page=6)

The theorem `A402837.next_intersection` in [A402837Solution.lean](A402837Solution.lean) states minimality using the cardinality of multisets with product equal to the input and at least two factors greater than one. It uses the product of the distinct prime divisors for the squarefree kernel. The separate theorem `A402837.count_at_next_intersection` gives 525,029 at the endpoint.

With Lean 4.33.1 and a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake exe cache get` inside that checkout. Then run the following commands from this proof directory.

```console
python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT
node check-every-integer.cjs
```

The Python command rebuilds the local Lean modules sequentially with `--trust=0` in a temporary directory. The Node.js command independently checks all positive integers through 70,761,600. It counts unordered factorizations by adding allowed factors in increasing order. At most one factor can exceed the square root of the bound, so the last loop can add the complete contribution of each larger factor using its cofactor. Every update checks for integer overflow. The four common terms in this range are 3, 2016, 4032 and 70761600.

Prepared with AI assistance for the Smart-turtle account.
