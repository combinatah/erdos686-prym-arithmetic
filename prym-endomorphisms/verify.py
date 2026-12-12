"""Check the two Frobenius field certificates with SymPy."""
import json
from pathlib import Path
from sympy import Poly, discriminant, isprime, factorint, symbols

x = symbols("x")
records = json.loads((Path(__file__).resolve().parents[1] /
                      "data/frobenius.json").read_text())
certificates = {
    7: ([1, 10, 27, 4, -34], 1259, {2: 7, 3863: 1}),
    11: ([1, 8, -11, -130, 39], 421, {2: 4, 13: 1, 31: 1, 14537: 1}),
}

def degrees(poly, prime):
    assert isprime(prime)
    factors = Poly(poly, x, modulus=prime).factor_list()[1]
    assert all(multiplicity == 1 for _, multiplicity in factors)
    return sorted(factor.degree() for factor, _ in factors)

assert __debug__
assert {record["p"] for record in records} == certificates.keys()
for record in records:
    p = record["p"]
    coefficients, split_prime, disc_factors = certificates[p]
    f = Poly.from_list(record["coefficients"], x)
    h = Poly.from_list(coefficients, x)
    assert Poly(x**4 * h.as_expr().subs(x, x + p/x).expand(), x) == f
    assert record["coefficients"][4] % p
    assert degrees(h, 5) == [1, 3]
    assert degrees(h, 7) == [4]
    assert degrees(f, split_prime) == [1]*6 + [2]
    assert factorint(discriminant(h)) == disc_factors
    print(f"p={p}: modular cycle types and quartic discriminant verified.")
