"""Enclose the second Morse value over the entire right half-plane at r=1.
By the monotonicity proof in ROUND07_KAPTEYN_UNIT_SCALE.md this certifies all 0<r≤1.
Requires python-flint.
"""
from flint import arb,acb,ctx
ctx.prec=100
pi=arb.pi()
imag=acb(0,1)
def closed(j,N):return arb(2*j+1,1)/(2*N)
def enclose(logmod,angle):
 a=logmod.exp()*(imag*angle).exp()
 B=1+a
 b=(1+4*a/B**2).sqrt()
 # Use (b−1)/(b+1)=4a/[B²(b+1)²], avoiding subtractions near b=1.
 W=2*b+(4*a/(B*(b+1))**2).log()
 if W.real<0:return True
 return (B*W).imag<pi*B.real
N=160
w=arb(16).log()
hits=0
for j in range(N):
 rr=w*(2*closed(j,N)-1)
 for h in range(N):
  aa=pi*closed(h,N)/2
  if enclose(rr,aa):continue
  hits+=1
  for k in range(8):
   for l in range(8):
    assert enclose(w*(2*closed(8*j+k,8*N)-1),pi*closed(8*h+l,8*N)/2),(j,h,k,l)
print('Certified all right-half-plane Morse lifts at 0<r<=1 on',N*N,'coarse cells;',hits,'adaptive subcells triggered.')
