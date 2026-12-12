"""Check the numerical inputs and the new first row. Run from ratio4/."""
from math import factorial
from projection import U, Q, arb, dist, enclose, j, small
from pathlib import Path


def verify():
    j.check_real_period_identity()
    logs, p, q = enclose(11400)
    assert len(logs) == 6
    powers = [9, 7, 7, 9, 11, 11, 11, 11]
    N = 150 * factorial(19) * 18**16
    assert 4 * 22 * 481 < 1024 * 21 * 2
    for (x, y), d, h in zip([*logs, (2, 0), (0, 2)],
                            [2, 4, 4, 2, 1, 1, 1, 1], powers):
        assert d*d * sum((x*s + y*t)**2 for s, t in zip(p, q)) < 1
        V = 2**h  # log V_i
        assert V >= 64 and 5*V*d*d >= 1024*9
        assert 5*V*N > 2*1024*3 and 5*V*N*N > 1024+168
    assert 2*sum(powers) == 152
    assert 2048*10 + 5121*7 < 6000*10 and 6000*10**9 < 27**9
    C = 46*10**1447 * 5**34 * 2**152
    assert C*6000*9**17 < 2**5110
    assert max(sum(map(abs, row)) for row in U) <= 16
    assert 32**2 * (3*2**5121+22) < 2**(2*2567)
    print('Checked logarithm norms, parameters and cutoff comparison.')

    m, n = map(int, Path('index/directional.txt').read_text().split())
    det = p[0]*q[1] - p[1]*q[0]
    a = (m*q[1] - n*p[1])/det
    b = (n*p[0] - m*q[0])/det
    assert abs(a + arb(4).root(5)*b) < 2**4310
    assert abs(b) < 2**8618
    assert all(dist(m*x+n*y)*2**2586 < 1 for x, y in logs[:5])
    assert dist(m*logs[5][0]+n*logs[5][1])*4 > 1
    assert Q(5, 2**(2586-2567)) + Q(2**4310, 8*2**4312) + Q(2**8618, 8*2**8624) < Q(1, 4)
    print('Excluded y >= 2^2156 under log(y) < 2^5120.')
    small()

    def P(t):
        return t*(t*t-1)*(t*t-4)
    assert all(P(x) != 4*P(y) for y in range(3, 32) for x in range(y+1, 2*y))
    print('Checked 3 <= y < 32 directly.')


if __name__ == '__main__':
    verify()
