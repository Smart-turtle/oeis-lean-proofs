# The exponent 358 belongs to OEIS A402898

For every integer $h\ge0$, $5$ is a square modulo $10^{4h+2}+1$. Set $s=10^h$, $u=10s^2$, $N=u^2+1=10^{4h+2}+1$, and $z=5s(u-1)$. Then

$$
z^2=25s^2(N-2u)
   =25s^2N-5u^2
   =(25s^2-5)N+5.
$$

In particular, take $h=89$. The OEIS entry identifies its membership criterion with this quadratic residue condition and records the case $358$ as unresolved. [OEIS A402898](https://oeis.org/A402898)

For a direct decimal witness, put $B=10^{358}$ and use the $z$ above at $h=89$. Since $z$ is even, $r=(B+z)/2$ is an integer. Moreover $2r+1=B+z+1\equiv z\pmod{B+1}$. Thus $(2r+1)^2\equiv5\pmod{B+1}$, so $r(r+1)\equiv1\pmod{B+1}$ because $B+1$ is odd. Put

$$
a=\frac{r(r+1)-1}{B+1}.
$$

The explicit integers satisfy $10^{357}\le a<a+1<10^{358}$ and $r(r+1)=aB+(a+1)$. The two halves each have 358 digits, and their concatenation is a 716-digit product of two consecutive integers.

The Lean file proves the identity for all $h$ and independently checks the decimal witness by exact integer arithmetic. The direct decimal statement uses no axioms.

## Direct witnesses for the entire family

For h = 0 take a = 61 and r = 78, since 61 concatenated with 62 gives 6162 = 78 × 79. For h ≥ 1 write t = 10ʰ/2, so the place value separating the two halves is B = 1600t⁴. The following integers work for every such t.

- r = 800t⁴ + 200t³ − 5t
- a = 400t⁴ + 200t³ + 25t² − 5t − 1

Expansion gives r(r + 1) = aB + (a + 1). Substituting t = x + 1 shows that a − B/10 and B − (a + 1) are polynomials in x with positive coefficients. Thus a and a + 1 each have exactly 4h + 2 digits. [Family theorem](A402898Family.lean)

The concrete 358-digit certificate in [A402898.lean](A402898.lean) uses Lean's standard library. To reproduce it, run `lean +leanprover/lean4:v4.33.1 --trust=0 A402898.lean`. To rebuild both Lean files from scratch, use a Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake exe cache get` in it, then run `python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT` from this directory.

Jianing Song posed the question and proved the equivalence with the quadratic-residue condition. [Original notes](https://oeis.org/A402898/a402898.pdf)

AI-assisted answer prepared for Smart-turtle.
