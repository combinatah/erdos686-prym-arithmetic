# Geometry and verified finite-field results

Put \(P(t)=t^5-5t^3+4t\). Let \(X\) be the projective closure of \(P(x)=4P(y)\).

## Smoothness and quotient

At an affine singularity both \(P'(x)\) and \(P'(y)\) vanish. The squared critical arguments satisfy \(5T^2-15T+4=0\). The squared critical values \(U=T(T-1)^2(T-4)^2\) satisfy
\[
R(U)=3125U^2-47500U+82944=0.
\]
The resultant of \(R(U)\) and \(R(16U)\) is \(2263329216000000000000=2^{18}3^6 5^{12}139\cdot349\).
Thus there is no affine singularity in characteristic zero or at 7 and 11. At infinity the leading form \(x^5-4y^5\) has simple roots in these characteristics. The smooth plane quintic has genus 6.

The involution \(i:(x:y:z)\mapsto(-x:-y:z)\) fixes the origin and the five geometric points at infinity. Riemann–Hurwitz gives quotient genus 2. On the dense open \(y\ne0\), set \(s=x/y,\ Y=y^2\). The invariant equation is
\[
(s^5-4)Y^2-5(s^3-4)Y+4(s-4)=0.
\]
Taking \(w=2(s^5-4)Y-5(s^3-4)\) gives
\[
C:\quad w^2=9s^6+64s^5-200s^3+64s+144.
\]
The discriminant of the sextic has absolute value \(2^{34}3^6 5^7 139\cdot349\), so this model also has good reduction at 7 and 11.

The Prym \(A=\operatorname{im}(1-i_*:J(X)\to J(X))\) is the connected kernel of the norm map, of dimension 4. The pullback of \(J(C)\) and \(A\) give an isogeny \(J(C)\times A\to J(X)\) over \(\mathbb Q\), and the decomposition applies at the indicated good primes.

## Exact point counts

For each \(q=p^n\), let \(m(v)=\#\{a\in\mathbb F_q:P(a)=v\}\). Then
\[
\#X(\mathbb F_q)=\sum_v m(v)m(4v)+\#\{a:a^5=4\}.
\]
The hyperelliptic model has two rational points at infinity at these primes; its affine count is obtained by counting square roots of the sextic. Hence the trace of the \(n\)-th power of Frobenius on \(A\) is \(\#C(\mathbb F_q)-\#X(\mathbb F_q)\).

| p | n | X | C | Prym trace |
|---|---|---|---|---|
| 7 | 1 | 26 | 16 | -10 |
| 7 | 2 | 54 | 44 | -10 |
| 7 | 3 | 320 | 328 | 8 |
| 7 | 4 | 2394 | 2452 | 58 |
| 11 | 1 | 25 | 17 | -8 |
| 11 | 2 | 129 | 127 | -2 |
| 11 | 3 | 1519 | 1397 | -122 |
| 11 | 4 | 14429 | 14451 | 22 |

Newton identities and the reciprocal symmetry of the Weil polynomial give the following coefficients in descending order (leading coefficient 1):

- p=7: 1, 10, 55, 214, 638, 1498, 2695, 3430, 2401.
- p=11: 1, 8, 33, 134, 523, 1474, 3993, 10648, 14641.

Evaluation at 1 yields 10942 and 31455, respectively.

## Rational torsion and a rank lower bound

Prime-to-p rational torsion injects under good reduction at p. The group orders above are coprime; moreover 7 does not divide 31455, and 11 does not divide 10942. Applying prime-to-p injectivity at the appropriate prime for each primary component proves \(A(\mathbb Q)_{\rm tors}=0\).

Let \(O=(0,0)\), which is fixed by the involution, and \(Q=(1,0)\). The class \(D=[Q-i(Q)]\) equals \((1-i_*)[Q-O]\) and belongs to \(A(\mathbb Q)\). It is nonzero: a principal divisor \(Q-i(Q)\) would yield a degree-one map from a genus-six curve to the projective line. Since the rational torsion is trivial, \(D\) has infinite order. Thus \(\operatorname{rank} A(\mathbb Q)\ge1\).

The [geometric endomorphism calculation](prym-endomorphisms/Prym-Endomorphisms.tex) uses the two Frobenius polynomials above. The exact rank and the full rational point set remain open here.
