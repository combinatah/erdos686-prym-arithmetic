"""Check the integer certificate by symbolic expansion, no solution search."""
import sympy as s
x,y=s.symbols("x y")
P=lambda t:t**5-5*t**3+4*t
B=313469*x**3+394372*x**2*y-513988*x*y**2-878516*y**3-312500*x+1250000*y
Q=1060*x**8-1375*x**7*y-271125*x**6*y**2-57776*x**6+262760*x**5*y**3+104004*x**5*y-301500*x**4*y**4-462500*x**4*y**2-293120*x**4+1582760*x**3*y**5+1081200*x**3*y**3+542480*x**3*y-1068000*x**2*y**6-1100000*x**2*y**4-1250000*x**2*y**2-1234496*x**2-22000*x*y**7+615504*x*y**5+1172480*x*y**3+1371968*x*y-1993040*y**8-2028416*y**6-2169920*y**4-2735936*y**2-5000000
R=s.Poly(64*B-Q*(P(x)-4*P(y)),x,y)
assert set(sum(m) for m,c in R.terms())=={11,13}
W=313469*x**3+394372*x**2-513988*x-878516
assert W.subs(x,1)==-684663
assert W.subs(x,s.Rational(4,3))==s.Rational(-3231628,27)<-119000
assert 64*684663==43818432
assert 119000*9>937500
assert 2**23*10**1818<10**2000
print("Integer contact certificate, sign bounds, and gap constant verified.")
