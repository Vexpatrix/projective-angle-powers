"""Numerical exploration for Section 3. This floating-point search proves no bounds."""
from math import cos, log, log1p, pi, sin


def search(a):
    """Sample 0 < y = 2t/pi < 1 and solve the two tests for p."""
    rows = []
    upper = float("inf")
    for i in range(1, 8000):
        y = i / 8000
        t = pi * y / 2
        c = cos(t)
        # (3) requires y**p > 1 - max(c**2, a*c). Since log(y) < 0,
        # the sampled restrictions on p from (3) are upper bounds.
        upper = min(upper, log1p(-max(c*c, a*c)) / log(y))
        gain = sin(t/2) * (1 - sin(t)) / max(a, cos(t/2))
        rows.append((log(y), c*c, c*(1-c), gain))

    def lower(gamma):
        # (4) requires y**p < 1 - (c**2 + gamma*g)/(1 + gamma*gain).
        return max(log1p(-(sq + gamma*g)/(1 + gamma*f)) / log_y
                   for log_y, sq, g, f in rows)

    bound, gamma = min((lower(j / 1000), j / 1000) for j in range(590, 671))
    return gamma, bound, upper


if __name__ == "__main__":
    print("Exploratory floating-point estimates on a finite grid only.")
    print("   A   multiplier   sampled lower   sampled upper")
    for a in (1, 0.98, 0.97, 0.96, 0.95, 0.94, 0.93):
        gamma, lower, upper = search(a)
        print(f"{a:5.2f}     {gamma:.3f}        {lower:.6f}        {upper:.6f}")
