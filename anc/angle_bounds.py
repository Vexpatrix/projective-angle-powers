"""Enclose the projective angle inequalities on their full parameter domains."""

from math import pi
from fractions import Fraction

import numpy as np
from flint import arb, ctx


def exact(value):
    if isinstance(value, Fraction):
        return arb(value.numerator) / value.denominator
    return arb(str(value))


def interval(left, right):
    return exact((left + right) / 2) + arb(0, exact((right - left) / 2).upper())


def certify(function, left, right):
    """Cover [left,right] with outward-rounded interval evaluations."""
    pending = [(left, right, 0)]
    accepted = 0
    while pending:
        a, b, depth = pending.pop()
        if function(interval(a, b)) > 0:
            accepted += 1
            continue
        if depth >= 35:
            raise ArithmeticError(f"cannot separate from zero on [{float(a)}, {float(b)}]")
        m = (a + b) / 2
        pending.extend(((a, m, depth + 1), (m, b, depth + 1)))
    return accepted


HALF_PI = None
LOW = Fraction(1, 1000000)
HIGH = 1 - LOW


def profiles(t, exponent):
    theta = HALF_PI * t
    c, sine = theta.cos(), theta.sin()
    ss = (theta / 2).sin()
    return theta, c, sine, ss, t**exponent - sine**2, c*(1-c)


def certify_uniform():
    exponent, gamma, gain = map(exact, ("1.59", "0.464", "0.238"))
    ceiling, slope = map(exact, ("0.00765", "0.09865"))
    low = exact(LOW)
    theta = HALF_PI * low
    # At zero, sin(theta/2) >= theta/2*(1-theta^2/24),
    # cos^2(theta) >= 1-theta^2, and 1-sin(theta) >= 1-theta.
    leading = low**(exponent-1) + gamma*HALF_PI**2*low/2
    sin_factor = HALF_PI/2 * (1-theta**2/24)
    assert leading < gamma*gain*(1-theta**2)*sin_factor*(1-theta)
    assert low*leading < ceiling*(1-theta**2)
    assert leading < slope*(1-theta**2)*sin_factor
    # At one, 1-t^lambda >= lambda*(1-LOW)^(lambda-1)*(1-t).
    assert exponent*exact(HIGH)**(exponent-1) > gamma*HALF_PI + HALF_PI**2*low

    def test(t):
        _, c, sine, ss, deficit, g = profiles(t, exponent)
        v = deficit + gamma*g
        c2 = c**2
        return min(value.lower() for value in (
            gamma*gain*c2*ss*(1-sine)-v, ceiling*c2-v, slope*c2*ss-v
        ))

    count = certify(test, LOW, HIGH)
    tau, rho, alpha = map(exact, ("0.285", "0.438", "0.419"))
    q = gain*(1+tau)/alpha
    a = (1+tau)*alpha/(((2-q*q).sqrt()-q)/2*(1-alpha)**2)
    heavy = (1+tau)/((1-rho)*tau)*(1+rho*tau)**2/(4*rho*tau)
    budget = 2*heavy*ceiling+a*slope
    assert budget < exact("0.966")
    print(f"Uniform 1.590: {count} intervals, budget {budget}")


def certify_dimension(dimension, exponent_text):
    exponent = exact(exponent_text)
    # Sampling only chooses rational witnesses. Every bound below is
    # subsequently verified on closed intervals using enclosing arithmetic.
    sample = np.linspace(float(LOW), float(HIGH), 10001)
    angle = pi*sample/2
    cos = np.cos(angle)
    sine = np.sin(angle)
    d = sample**float(exponent_text)-sine**2
    g = cos*(1-cos)
    c2 = cos**2
    profile = c2*np.tan(angle/2)*(1-sine)
    eta = Fraction(str(round(float(np.max(d/c2))+0.00001, 6)))
    low = exact(LOW)
    angle_low = HALF_PI * low
    assert low**exponent < exact(eta)*(1-angle_low**2)
    assert exponent*exact(HIGH)**(exponent-1) > HALF_PI**2*low

    def eta_test(t):
        _, c, _, _, deficit, _ = profiles(t, exponent)
        return exact(eta)*c**2-deficit

    count = certify(eta_test, LOW, HIGH)
    pieces = [(Fraction(0), eta, 0)]
    witnesses = []
    while pieces:
        left, right, depth = pieces.pop()
        x = exact(right/(1-right))
        assert 1-dimension*x > 0
        k = ((1+x)+((1+x)**2-(1-dimension*x)**2).sqrt())/(1-dimension*x)
        approximate_k = float(k.upper())
        needed = d-float(left)*c2
        change = profile/approximate_k-g
        gamma_min = max(0.01, np.max(needed[change > 0]/change[change > 0]))
        gamma_max = min(0.8, np.min(needed[change < 0]/change[change < 0]))
        if gamma_min + 1e-5 < gamma_max:
            gamma_text = f"{(gamma_min+gamma_max)/2:.9f}"
            gamma = exact(gamma_text)
            try:
                assert gamma*((1-angle_low**2)*HALF_PI/2*(1-angle_low)/k
                              -HALF_PI**2*low/2) > low**(exponent-1)
                assert exponent*exact(HIGH)**(exponent-1) > gamma*HALF_PI + HALF_PI**2*low

                def check(t):
                    theta, c, sine, _, deficit, g = profiles(t, exponent)
                    change = c**2*(theta/2).tan()*(1-sine)/k-g
                    return gamma*change-deficit+exact(left)*c**2

                count += certify(check, LOW, HIGH)
            except (ArithmeticError, AssertionError):
                pass
            else:
                witnesses.append((left, right, gamma_text))
                continue
        if depth >= 20:
            raise ArithmeticError(f"no witness for d={dimension}, r in {left, right}")
        mid = (left+right)/2
        pieces.extend(((left, mid, depth+1), (mid, right, depth+1)))
    print(f"d={dimension:3}, lambda={exponent_text}, eta<={float(eta):.6f}: "
          f"{len(witnesses)} moment intervals, {count} angle intervals")


if __name__ == "__main__":
    ctx.dps = 40
    HALF_PI = arb.pi()/2
    certify_uniform()
    for dimension, exponent in [(2, "1.320"), (3, "1.327"), (4, "1.333"),
                                (5, "1.339"), (6, "1.345"), (7, "1.350"),
                                (8, "1.355"), (9, "1.359"), (10, "1.363"),
                                (50, "1.464"), (100, "1.516")]:
        certify_dimension(dimension, exponent)
