# Finite probe

For every integer through 65536, positive-pair arrivals with greedy insertion give
406 positive terms and maximum excess 203.
Recount all unordered pairs on the resulting list to check nonnegativity, both contact zeros,
unique contact representations and the exact sum count in every completed open gap.

For dyadic cutoffs 2^3 through 2^15, probe the periods, widths and starts listed in
`covers`. Selecting n terms from periodic intervals of width w gives n(n+1)/2 unordered
sums in K intervals each containing 2w−1 integers, where K counts distinct sums of
period indices. Each interval contributes at most 2w−1 plus the peak excess through
twice the cutoff, by truncation to positive integers and nonnegativity at the left endpoint.

This finite probe checks examples only. It does not show that narrow covers occur indefinitely.

The radial comparison is also tested over rational radii on finite supports
from Rosen, a sparse control and an interval. Their exact errors continue
linearly after the final sum, so the geometric series and its first two
moments evaluate the entire tail. See `probe_radii` for the grid.

For the same finite supports, evaluate the full signed excess generating
function including the linear tail at positive and negative rational
arguments of modulus 1−1/X with X in {2,13,4096}. Check the exact identity
and triangle inequality. These real inputs test the diagonal convention.
The infinite-frequency premise receives no certification from this probe.

## One frequency at one scale

Set X = 2^20, η = 3/20, δ = 1/40, m = 889, and
z = (1−1/X)(m²−1+2mi)/(m²+1). The integer frequency test checks
2^−33 ≤ |1−z|² ≤ 2^−17, exactly the squared band in `MovingPeaks`.
For this scale the required squared modulus is 2^17.

The greedy pass through 11534336 returns
5410 positive terms. Their JSON list
with the standard Python separators has SHA-256
`e50880afd50f5eacde2a3d33670943ca1dab6cd4e12a90b29520ec50e8c223bc`.
The full infinite series, including term zero, has
504 ≤ |F(z)| ≤ 540.
This verifies a single instance of the condition. Arbitrarily large X are required.

For rigor, use Gaussian integers at scale B = 2^100. Rounding both
coordinates down costs less than 2/B in norm. Approximation errors in
units of 1/B propagate under multiplication as at most e + f + ef/B + 2
because both exact factors have modulus at most 1. For a product of n copies
of z, induction on its expression tree gives error at most 5n−3 units.
The base costs 2, the cross term is at most 1 by (5 cutoff)^2 < B, and
multiplication by the initial unit is exact. Binary powering stays within
the cutoff. Add the errors for all terms and bound the omitted tail by
X |z|^cutoff, enclosing the latter power by the same calculation.
Integer square root rounds each computed modulus down by less than one unit.

At the same z, both smooth comparison sets in `smooth` have upper bound
below the required modulus. They use rational quadratic coefficient 355/904
and shift 854/1000, rounding either to nearest integer or down to a multiple
of three followed by adding one. Repeated values are included once.
These controls make no asymptotic claim. The planted checks respectively
place a selected term at 2 and demand too much Fourier mass from a finite interval.

## Three scales with a sharper tail

Use the same m with η = 1/8 and δ = 1/80. For each X, raising the
squared band to power 40 requires X^−69 ≤ |1−z|^80 ≤ X^−31.
The peak test requires |F(z)|^16 ≥ X^7. The respective lower bounds are

| X | certified lower bound |
|---|---|
| 2^20 | 521 |
| 2^21 | 863 |
| 2^22 | 964 |

Let N be the cutoff above. Every block (N+jX,N+(j+1)X] for j ≥ 0 contains
at most 1+⌊√(2X)⌋ terms. Indeed, the first and last of m+1 such terms have
span at most X, less than the first term. The triangular jump of DavidS416
(credited by Javi Lopez, [EPAD h8s78e](https://erdosproblemaday.com/submission/h8s78e))
gives span at least m(m+1)/2. See `local_span` in [Packing.lean](../../Packing.lean).
For both controls, every index past the cutoff exceeds 4800, hence
successive gaps exceed 3700 by subtraction of the quadratics, even allowing
three units of rounding. As X ≤ 2^22, X/3700 ≤ √(2X), giving the same block bound.

Sum the resulting geometric bound
(1+⌊√(2X)⌋) |z|^N / (1−|z|^X) using upper enclosures for both powers.
The verifier takes the better of this and the all-integer bound. It also checks
the triangular inequality directly on all eligible pairs of selected terms up
to the small cutoff in the first section. No finite number of these scale
checks establishes the frequent occurrence premise.

## Removing the smooth pole

At the lower band edge the pole can by itself
exceed the raw squared threshold when X^δ < 2. Hence the selected
points are also checked against the pole-subtracted condition
|F(z)²−2/(1−z)| ≥ X^(7/8), twice the threshold in `ResidualPeaks`.
For a rational upper bound P = ⌈2/Im z⌉ on the pole magnitude, subtract
P from the squared lower enclosure and add P to the squared upper control
enclosure. Compare eighth powers to X^7. The test only compares these
specific frequencies, without optimizing over either control.
