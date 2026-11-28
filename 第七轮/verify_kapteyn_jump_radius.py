"""Exclude the second Morse image from every post-cut radial arc for 0<r<=1."""
from flint import arb,acb,ctx
ctx.prec=80
I=acb(0,1);pi=arb.pi();M=arb(16).log()
def cell(j,n):return arb(2*j+1,1)/(2*n)
def ok(j,k,l,n):
 loga=M*(2*cell(j,n)-1);theta=pi*cell(k,n)/2
 r=(1+3*cell(l,n))/4
 res=min((r.log()+1+r).upper(),(r.log()+2+loga).upper(),arb(2))
 if res<=0:return True
 a=loga.exp()*(I*theta).exp();B=1+a
 if abs(B).lower()*(pi/2-1)>2*res:return True
 b=(1+4*a*r/(B*B)).sqrt()
 W=2*b+(4*r).log()+acb(loga,theta)-2*B.log()-2*(b+1).log()
 return abs(B).lower()*min(abs(W+I*pi).lower(),abs(W-I*pi).lower())>2*res
counts=[0]*13
def cover(j,k,l,n,d):
 if ok(j,k,l,n):counts[d]+=1;return
 assert d<11,(j,k,l,n)
 for a in (2*j,2*j+1):
  for b in (2*k,2*k+1):
   for c in (2*l,2*l+1):cover(a,b,c,2*n,d+1)
N=8
for j in range(N):
 for k in range(N):
  for l in range(N):cover(j,k,l,N,0)
 print('radii',j,counts,flush=True)
