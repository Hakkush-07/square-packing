"""Real-arithmetic inputs to TiltedRows.envelope and closed_bound.

Negate each implication over the reals. Every check must return unsat.
All coefficients are exact. No sampling and no floating point bounds.
"""

from z3 import And, Not, Q, Reals, SolverFor, unsat


def prove(name, conditions, conclusion):
    solver = SolverFor("QF_NRA")
    solver.set(timeout=30000)
    solver.add(*conditions, Not(conclusion))
    result = solver.check()
    if result != unsat:
        raise ValueError((name, result, solver.reason_unknown()))
    print("Checked", name)


def check():
    k, x, N, y, c, s, C = Reals("k x N y c s C")
    # x^3 = 5k and A = x^2/5. The inequalities for N enclose the rounded width.
    large = [k >= 47, x > 0, x**3 == 5*k]
    rounded = [N >= x*x/5 + 2*x/3 - Q(1, 2), N <= x*x/5 + 2*x/3 + Q(1, 2)]
    prove("row length", large + rounded, And(x > 6, N >= 8, 2*N <= k))

    # C is the term subtracted in TiltedRows.gain. Clear the positive c.
    d = Q(2, 5)
    tilt = [N >= 8, c > 0, s > 0, s < Q(45, 100), c*c + s*s == 1, N*c + s == N-d]
    cost = c*C == c*(2*N-1+2*d+2*(N*s+c))*(1-d-s) + 2*(N-1)*d*(c+s)
    prove("end cost", tilt + [cost], C < 2*N - Q(132, 100) - Q(9, 2)*s)

    # Eliminate c and put y = sqrt(5N).
    root = (y*y - 2 - 5*s)**2 + y**4 * s**2 == y**4
    prove("sine equation", tilt + [y*y == 5*N], root)
    prove("sine bounds", [y > 6, s > 0, root],
          And(2 < y*s, s*y**3 <= 2*y*y + 5*y + Q(21, 4)))
    interval = [y*y >= x*x + Q(10, 3)*x - Q(5, 2), y*y <= x*x + Q(10, 3)*x + Q(5, 2)]
    prove("width interval", rounded + [N >= 8, y > 0, y*y == 5*N], And(y > 6, *interval))

    # Multiply 2ks + C by y^3. Keep a hundredth of slack in the strict count.
    loss = 2*x**3/5 * (2*y*y + 5*y + Q(21, 4)) + (2*y*y/5 - Q(132, 100))*y**3 - 9*y*y
    prove("rounded width loss", [x >= 6, y > 6, *interval],
          loss < (6*x*x/5 + 2*x - Q(251, 100))*y**3)
    # The missing small sizes in the closed formula use a grid or the 34 strip.
    target = 6*k/5 - 6*x*x/5 - 2*x + Q(5, 2)
    prove("initial grid", [x**3 == 5*k, k >= 1, k <= 34], target < 0)
    prove("single strip", [x**3 == 5*k, k >= 35, k <= 46], target < 6)
    for n, start, rate, denominator in [(23, 181, 1, 2), (220, 6250, 1, 1)]:
        prove(f"averaging at width {n}", tilt + [N == n, k >= start, cost],
              2*k*(1-d-s) - C > k*rate/denominator - 1)


if __name__ == "__main__":
    check()
