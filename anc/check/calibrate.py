#!/usr/bin/env python3
"""Article I. Independent integer and rational checks. No floating point or Lean import."""
from fractions import Fraction as Q
import csv
from pathlib import Path

def require(ok, label):
    if not ok:
        raise SystemExit("failed: "+label)

# (stage, odd factor, bit shift, decimal exponent, strict upper tower index)
labels = ['01-prime-scale', '02-board-and-rank', '03-first-prime-group', '04-stride-gap-subdivision', '05-support-width', '06-height-and-precision', '07-lower-prime-scale']
rows = [
    (1,1,49,101000202101,335515408998),
    (2,1,49,48472,161070),
    (3,3,48,48462,161037),
    (4,3,48,45102,149876),
    (5,3,48,16622,55267),
    (6,3,48,2782,9292),
    (7,3,38,2782,9282),
]
# Bound log_2 10 without creating the 101-billion-digit integer.
require((1<<6107016)<10**1838395, "lower comparison")
require(10**1936274<(1<<6432163), "upper comparison")
for j,m,a,e,k in rows:
    if j == 1:
        require((k-a-1)*1838395 < 6107016*e and e*6432163 < 1936274*(k-a), "first stage")
    else:
        f = (m<<a)*10**e
        require((1<<(k-1)) < f < (1<<k), labels[j-1])
    print(labels[j-1],m,a,e,k,sep="\t")
require(all(j[-1] > r[-1] for j,r in zip(rows,rows[1:])), "strict descent")
require((3<<38)*1024 == 3<<48, "last two binary exponents")

s=10**10
b=10*s**124
U=b*b*s**30
T=1<<35
L=s**92
N=L*s+2
J=3*s**124
u=42000000
t=4*u
require(U==10**2782 and 24*T==3<<38, "scale")
require(2*(N+1)*(s**31+1)<=J and 3*(J+2*(N+1)+1)<=b, "schedule")
require(N+J<=b and 5*(N+1)<=b and b<=s**125, "dimensions")
require(3**20+1<=s and 4*s**30<=s**31, "stride")
require(100*(t+1)**2<=2**100 and 2**33<=s and t+100<=33*124*42000, "cost")
require(4+40*t<=33*124*50000*38 and 60*50000*3000<T, "boundary")
require(10610*125*24<T and 18600000000+80003<T, "prime scale")
require(4*4*6*T<Q(69,100)*s*s and 102*3000<T, "local margin")
require(8*b*s**30+2*b<=b**102 and 4*T<=8*s**30, "supply")
require(233+2000*s**24+s**23 < s**25//100, "channel saving")
require(10*Q(117,64)+3==Q(681,32)<22 and 41/Q(41,8)==8, "rank")
require(Q(3,2)*Q(272,100)**17*Q(8,7)<u, "contour")
require(7+110001*3000 < U//5 and 50000*3000<U//10, "degree and substitution")
require(8*(2*T+1)+Q(1,5)<16*T+16<16*T+16+Q(1,10)<24*T*Q(69,100), "strict budget")
# Proof by geometric majorants of the positive Taylor tails.
def exp_interval(x,k):
    term=S=Q(1)
    for j in range(1,k+1):
        term*=x/j
        S+=term
    require(x<k+2,"tail")
    return S, S+term*x/(k+1)/(1-x/(k+2))
require(exp_interval(Q(1),11)[1]<Q(272,100),"e < 2.72")
require(exp_interval(Q(69,100),10)[1]<2 and exp_interval(Q(7,10),8)[0]>2,"log 2")
require(exp_interval(Q(7),20)[0]>1000,"log 1000")

# Specialized height and saving inequalities used in Section 3, for m > 0.
require(8*s**30*(2*T+1) <= b, 'log n <= b^2')
require(48 < b and 2 <= b, '3 b^42212 < b^47400/16 and b^49000 <= A/2')
require(Q(8,16)+Q(8,1000)<=1, 'eight-letter height')
require(Q(99,100)*48000 == 47520, 'eventual reference precision')
