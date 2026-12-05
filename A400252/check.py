"""Compare the direct divisor calculation, closed formula, and strict records."""
import argparse
from pathlib import Path


def check(limit, table=None):
    all_factors = [[] for _ in range(limit + 1)]
    direct = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if all_factors[p]:
            continue
        for n in range(p, limit + 1, p):
            q, r = 1, n
            while r % p == 0:
                q *= p
                r //= p
            all_factors[n].append((p, q))
        power = p
        while power <= limit:
            for n in range(power, limit + 1, 2 * power):
                direct[n] += power // p
            power *= p

    power2, power3 = {1}, {1}
    while (next_power := max(power2) * 2) <= limit:
        power2.add(next_power)
    while (next_power := max(power3) * 3) <= limit:
        power3.add(next_power)
    expected = (power2 | power3) - {3, 9}
    records, best = set(), -1
    for n in range(1, limit + 1):
        factors = all_factors[n]
        compressed = (
            factors[0][1] // 2
            if n % 2 == 0
            else sum((q - 1) // (p - 1) for p, q in factors)
        )
        assert direct[n] == compressed, n
        if direct[n] > best:
            records.add(n)
            best = direct[n]
    assert records == expected
    print(f"Checked {limit} terms and {len(records)} strict records.")
    if table is not None:
        count = 0
        for row in table.read_text(encoding="utf-8").splitlines():
            fields = row.split()
            if len(fields) != 2 or not all(part.isdigit() for part in fields):
                continue
            n, expected_value = map(int, fields)
            if n <= limit:
                assert direct[n] == expected_value, n
                count += 1
        print(f"Matched {count} rows of the published table.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100_000)
    parser.add_argument("--table", type=Path)
    args = parser.parse_args()
    check(args.limit, args.table)
