"""Exact critical-value resultant checks for the length-five plane model."""
from sympy import symbols, resultant, diff, expand, factorint

x, t = symbols("x t")
P = x*(x*x-1)*(x*x-4)
R = resultant(diff(P,x),t-P,x)
assert expand(R-(3125*t**4-47500*t**2+82944)) == 0
S = abs(int(resultant(R,R.subs(t,4*t),t)))
assert factorint(S) == {2:36,3:12,5:24,139:2,349:2}
print("Critical-value polynomial:", R)
print("Resultant factors:", factorint(S))
