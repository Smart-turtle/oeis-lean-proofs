# Record positions in OEIS A400252

The strict records are exactly the powers of 2 and the powers of 3, with positions 3 and 9 omitted. Position 1 is a record by the usual convention for the first term. [OEIS A400252](https://oeis.org/A400252)

Let $a(n)$ be the exponent of 2 in A380459$(n)$. In A276086$(x)$ the exponent of 2 is the first primorial digit, namely $x\bmod 2$. A349394 is zero except at prime powers, where A349394$(p^j)=p^{j-1}$ for $j\ge1$. Taking 2-adic valuations in the product defining A380459 gives

$$
a(n)=\sum_{\substack{p^j\mid n,\ j\ge1\\ n/p^j\text{ odd}}}p^{j-1}.
$$

For even $n$, write $n=2^e m$ with $m$ odd. The only summand comes from $p^j=2^e$, so $a(n)=2^{e-1}$. If $m>1$, then the earlier position $2^e$ already has this same value, hence $n$ is not a strict record. [OEIS A380459](https://oeis.org/A380459)

For odd $n$, the contribution of a prime power $q=p^e$ in the factorization is $(q-1)/(p-1)\le(q-1)/2$. The inequality $\sum_i(q_i-1)\le\prod_i q_i-1$ follows by induction from $(x-1)+(y-1)\le xy-1$ for positive integers $x,y$. It follows that $a(n)\le(n-1)/2$, with equality for powers of 3. Together with the even formula this proves $a(n)\le\lfloor n/2\rfloor$ for every positive $n$.

If odd $n$ is a power of a prime other than 3, then $p\ge5$, so $a(n)\le(n-1)/4$. If odd $n$ has at least two distinct prime divisors, split its prime powers into two nonempty groups with products $x,y$. Applying the sum bound to the groups gives

$$
a(n)\le\frac{(x-1)+(y-1)}2\le\frac{xy}4=\frac n4,
$$

where the second inequality is $(x-2)(y-2)\ge0$. Thus every odd $n$ outside the powers of 3 has $a(n)\le n/4$. Choose the largest power of 2 below it, say $2^e$. Then $n<2^{e+1}$ and the earlier term $a(2^e)=2^{e-1}$ exceeds $n/4$. Therefore no such $n$ sets a record.

At any even power of 2, the value is exactly $n/2$, strictly larger than $\lfloor m/2\rfloor$ for every earlier $m$. At an odd power of 3 the value is $(n-1)/2$, and only position $n-1$ could equal it. The even formula shows equality exactly when $n-1$ is a power of 2. For completeness, if $3^j=2^i+1$ with $i\ge2$, reduction modulo 4 gives even $j$. Then $2^i=(3^{j/2}-1)(3^{j/2}+1)$. The two factors are powers of 2, both even differing by 2, so they are 2 and 4. This gives $n=9$. The case $i=1$ gives $n=3$, and $i=0$ gives no power of 3. Thus exactly 3 and 9 are omitted. [OEIS A006899](https://oeis.org/A006899)

The Lean theorem `A400252.original_record_positions` in [A400252Solution.lean](A400252Solution.lean) starts from the 2-adic valuation of the divisor product. [A400252Source.lean](A400252Source.lean) proves the reduction to a sum over prime powers. [A400252.lean](A400252.lean) classifies the strict record positions.

AI-assisted answer prepared for Smart-turtle.

To rebuild from an empty proof directory, run `python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT` using Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and its pinned Lean 4.33.1 toolchain.
