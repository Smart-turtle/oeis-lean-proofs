"""Reproduce the three finite digit-sum certificates using ordinary base ten."""
from math import comb

T = 10**20
A = 5 * T**4 + 3 * T**3 - 2 * T**2 + 6 * T + 2
certificate = {2: [421, 428, 421], 3: [314, 321, 321, 314], 4: [229, 277, 258, 277, 229]}


def digit_sum(n):
    return sum(map(int, str(n)))


assert A % 10 == 2
for r, row in certificate.items():
    blocks = [comb(r, i) * A**r for i in range(r + 1)]
    assert max(blocks) < 10**324
    assert [digit_sum(block) for block in blocks] == row
    assert sum(row) == 1270
    print(r, row, sum(row))
for k in (324, 325, 450):
    n = A * (10**k + 1)
    assert n % 10 == 2 and all(digit_sum(n**r) == 1270 for r in certificate)
