"""Independent computation for the first odd value in OEIS A401272."""
from bisect import bisect_right
from itertools import accumulate

limit = 118965
proper = [0] * (limit + 1)
for divisor in range(1, limit // 2 + 1):
    for number in range(2 * divisor, limit + 1, divisor):
        proper[number] += divisor
abundants = [n for n in range(1, limit + 1) if proper[n] > n]
evens = [n for n in abundants if n % 2 == 0]
odds = [n for n in abundants if n % 2 == 1]
lower = list(accumulate(abundants, initial=0))
even_lower = list(accumulate(evens, initial=0))


def find_even_witness(n, max_sum):
    # Keep the first n-1 even abundant numbers and replace the last one.
    fixed = even_lower[n - 1]
    for last in evens[n - 1:bisect_right(evens, max_sum - fixed)]:
        if proper[fixed + last] > fixed + last:
            return fixed + last
    return None


def find_minimal(n, max_sum):
    # Enumerate increasing choices. The sum of the smallest available values
    # prunes branches, including all possible extensions of the current prefix.
    best = max_sum + 1
    choice = None

    def visit(i, remaining, total, used):
        nonlocal best, choice
        if remaining == 0:
            if total < best and proper[total] > total:
                best, choice = total, tuple(used)
            return
        while i + remaining <= len(abundants) and total + lower[i + remaining] - lower[i] < best:
            used.append(abundants[i])
            visit(i + 1, remaining - 1, total + abundants[i], used)
            used.pop()
            i += 1

    visit(0, n, 0, [])
    return best, choice


print('First odd abundant numbers:', odds[:4])
print('Any sum of 240 or more terms is at least', lower[240])
assert lower[240] > limit
exceptions = []
for n in range(1, 239):
    # Every odd sum includes at least one odd abundant. Below the check bound
    # the least odd can be accompanied by the least n-1 evens. Any alternative
    # that includes the second odd is more expensive when there are at most n-1
    # accompanying terms under that second odd.
    if n > 1:
        assert evens[n - 2] < odds[1]
    odd_lower = odds[0] + even_lower[n - 1]
    # If the chosen odd is not the least odd, drop that larger odd. The best
    # remaining n-1 unrestricted terms can include the least odd instead.
    assert odds[1] + lower[n - 1] >= odd_lower
    even_witness = find_even_witness(n, odd_lower - 1)
    if even_witness is None:
        exceptions.append(n)
        best, nums = find_minimal(n, odd_lower + 60)
        assert nums is not None and best % 2 == 0
        print(f'a({n})={best}, at excess {best - lower[n]}')
print('Needed a different even witness:', exceptions)
answer, terms = find_minimal(239, limit)
assert terms is not None and answer == 118965 and len(set(terms)) == 239
print('a(239)=', answer, '; sum of proper divisors=', proper[answer])
print('First 239 abundant numbers sum to', lower[239])
print('Items removed from the first 239:', sorted(set(abundants[:239]) - set(terms)))
print('Items inserted instead:', sorted(set(terms) - set(abundants[:239])))
