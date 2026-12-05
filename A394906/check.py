from math import isqrt
limit=3000
primes=[p for p in range(2,limit+1) if all(p%q for q in range(2,isqrt(p)+1))]
maxval=[None]*(limit+1)
maxval[0]=0
decimal_weight=1
for p in primes:
    previous=maxval
    maxval=previous[:]
    for n in range(p,limit+1):
        choices=[previous[n-d*p]+d*decimal_weight for d in range(min(9,n//p)+1) if previous[n-d*p] is not None]
        maxval[n]=max(choices,default=None)
    decimal_weight*=10
for n in range(2,limit+1):
    digits=str(maxval[n])
    assert all(c in '01' for c in digits[:-2]) and str(maxval[n]%100).zfill(2) in {'00','01','02','10','20'},(n,digits)
print('The generic bounded-digit optimization checks every n from 2 through 3000.')
