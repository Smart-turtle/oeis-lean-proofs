"use strict";
const bound = 70761600;
const root = Math.floor(Math.sqrt(bound));
const counts = new Uint32Array(bound + 1);
counts[1] = 1;
function addCount(product, ways) {
  const sum = counts[product] + ways;
  if (sum > 0xffffffff) throw new RangeError("Factorization count overflow");
  counts[product] = sum;
}
// First count factorizations all of whose parts are at most root.
for (let f = 2; f <= root; ++f) {
  for (let j = 1, product = f; product <= bound; ++j, product += f) {
    addCount(product, counts[j]);
  }
}
// At most one larger part can occur. Its cofactor has already been fully counted.
for (let j = 1; j <= root; ++j) {
  const ways = counts[j];
  for (let product = (root + 1) * j; product <= bound; product += j) {
    addCount(product, ways);
  }
}
const primes = [2,3,5,7,11,13,17,19,23,29,31,37];
function initialSupport(n) {
  for (const p of primes) {
    if (n % p) return n===1;
    while (n % p===0) n/=p;
  }
  return n===1;
}
let best = 0; const intersection = [];
for (let n=1;n<=bound;n++) {
  if (counts[n] < best) continue;
  best=counts[n];
  if (!initialSupport(n)) intersection.push([n, counts[n], counts[n]-1]);
}
console.log(JSON.stringify({bound, intersection, max: best, previousTie: counts[59875200]}));
