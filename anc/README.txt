A dimension-free bound for powers of the projective angle
Daniel Duncan
Ancillary material for Sections 3 and 4

Exact verification of Lemma 2

For the exact check use Python 3.10 or later. No third-party modules, network, input files or
floating-point arithmetic are needed. From this directory run

    python angle_bounds.py

Expected output

    Both strict comparisons passed on 329 closed intervals in [1/100,99/100].

The script starts with that whole interval in y = 2t/pi. It bisects a
closed interval only when one of (9) and (10) has failed to give a strict
bound. Failure to separate after 30 bisections stops the run with an error.
It then checks both margins again on the ordered, contiguous cover.

The function point constructs one-sided sine and cosine bounds with exact
rational Taylor sums, the common remainder 2*x^22/22! and the argument
allowance 2^-62. It finds consecutive multiples YL, YU of 2^-32 by
bisection and checks YL^10 <= y^13 <= YU^10. The function margins uses
these endpoint enclosures to give lower bounds valid on an entire cell.
The mathematical justifications and both end ranges are in Section 4.
The Python check covers only the middle interval.

The standalone Lean package includes the grid in Interval/Data.lean.
With the full distribution unpacked, use the following command here
to check that the generated module agrees with the supplied one.

    python angle_bounds.py --compare ../ProjectiveAngle/ProjectiveAngle/Interval/Data.lean

It should also print "Lean certificate reproduced." Line endings are
normalized for comparison. To generate a separate copy, choose a fresh
output filename and run

    python angle_bounds.py --emit regenerated.lean

Each row contains y, YL and YU. The three lists share their boundary
rows. Lean checks the power bounds, the grid and both inequalities
using exact arithmetic in the kernel. It independently derives the
trigonometric enclosures and proves the analytic end estimates.
Building the formalization does not require Python.

Optional numerical exploration for Section 3

    python explore.py

This separate program uses floating point from the standard library.
For each A it samples y = i/8000 for i = 1,...,7999. It replaces 0.95 by A
in (3) and F, replaces 0.63 by j/1000 in (4) for j = 590,...,670, and
allows the exponent p in W to vary. Since log(y) < 0, (3) gives an upper
limit on p and (4) a lower limit. For each multiplier take the largest
sampled lower limit and then minimize over the tested multipliers.
The sampled upper limit from (3) does not depend on the multiplier.

With A = 1 the smallest sampled lower limit is about 1.303, and with
A = 0.95 it is about 1.296. This search explains the choice of constants.
It cannot establish a bound on an interval or an optimal exponent.
It is independent of angle_bounds.py and is never called by Lean.
