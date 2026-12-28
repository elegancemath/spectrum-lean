from fractions import Fraction as Q
from decimal import Decimal, getcontext
getcontext().prec=70
s=10**10;b=10*s**124;U=b*b*s**30;ta=2**35;N=s**93+2;J=3*s**124;t=168000000
checks={
 'U': U==10**2782,
 'inner tower bracket': 2**9243<3*10**2782<2**9244,
 'outer tower bracket': 2**9281<3*2**38*10**2782<2**9282,
 'schedule 1':2*(N+1)*(s**31+1)<=J,
 'schedule 2':3*(J+2*(N+1)+1)<=b,
 'schedule 3':N+J<=b and 5*(N+1)<=b,
 'log b bound':1241*Q(2303,1000)<3000,
 'prime scale 1':102*3000<ta,
 'prime population':8*b*s**30+2*b<=b**102,
 'prime scale 2':10610*125*24<ta and 18600000000+80003<ta,
 'admission':4*4*6*ta<=Q(69,100)*s*s,
 'prime packet':4*ta<=8*s**30,
 'charge':2**33<=s and t+100<=33*124*42000,
 'step length':Q(3,2)*Q(272,100)**17*Q(8,7)<42000000,
 'tile width':4+40*t<=33*124*50000*38,
 'tile room':60*50000*3000<ta,
 'matrix charge':100*(t+1)**2<=2**100,
 'geometry saving':Q(1,100)*s**2>233*Q(1,s**23)+2000*s+1,
 'leading height overhead':7+110001*3000<Q(1,5)*U,
 'height slack':8*(2*ta+1)+Q(1,5)<16*ta+16,
 'log A overhead':50000*3000<Q(1,10)*U,
 'accuracy slack':16*ta+16+Q(1,10)<24*ta*Q(69,100),
}
for k, v in checks.items():
 assert v,k
 print(k,'PASS')
print('Number of exact checks:',len(checks))
print('log2(log2(C)) =',Decimal(3).ln()/Decimal(2).ln()+38+2782*Decimal(10).ln()/Decimal(2).ln())
print('Lower bound for ratio log(C)/log(AH*) >',Decimal(24*ta)*Decimal('0.69')/(Decimal(16*ta+16)+Decimal('0.1')))
# Independent rational enclosure of logarithms by positive atanh series.
def log_interval(n,terms=200):
    z=Q(n-1,n+1)
    lower=2*sum((z**(2*j+1)/Q(2*j+1) for j in range(terms)),Q(0))
    upper=lower+2*z**(2*terms+1)/(Q(2*terms+1)*(1-z*z))
    return lower,upper
l2,u2=log_interval(2);l3,u3=log_interval(3);l10,u10=log_interval(10)
for name,c,a,d,k in [
    ('01-prime-scale',1,49,101000202101,335515408998),
    ('02-board-and-rank',1,49,48472,161070),
    ('03-first-prime-group',3,48,48462,161037),
    ('04-stride-gap-subdivision',3,48,45102,149876),
    ('05-support-width',3,48,16622,55267),
    ('06-height-and-precision',3,48,2782,9292),
    ('07-lower-prime-scale',3,38,2782,9282),
]:
    lo=a+d*l10/u2+(l3/u2 if c==3 else 0)
    hi=a+d*u10/l2+(u3/l2 if c==3 else 0)
    assert k-1<lo<hi<k,name
    print(name,'strict double tower bracket',k-1,k,'PASS')
