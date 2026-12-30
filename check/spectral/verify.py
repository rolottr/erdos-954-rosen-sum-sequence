"""Finite probes for Rosen contact identities and a cover bound."""
from math import isqrt
from array import array
import hashlib
import json
from pathlib import Path
import sys
from itertools import combinations_with_replacement

LIMIT = 65536
UNIT = 2**100
SCALE = 2**20
CUTOFF = 11*SCALE
REFERENCE = (1, 3, 5, 9, 13, 17, 24, 31, 38, 45)


def need(test, message):
    if not test:
        print("VIOLATION:", message)
        raise SystemExit(10)


def greedy(limit):
    arrivals = array('H', [0]) * (limit + 1)
    terms = []
    count = 0
    for x in range(1, limit + 1):
        count += arrivals[x]
        if count < x:
            terms.append(x)
            count += 1
            for y in terms:
                if x + y > limit:
                    break
                arrivals[x + y] += 1
    return terms


def recount(terms, limit):
    hist = [0] * (limit + 1)
    for x in terms:
        hist[x] += 1
    for x, y in combinations_with_replacement(terms, 2):
        if x + y <= limit:
            hist[x + y] += 1
    errors = [0]
    for multiplicity in hist[1:]:
        errors.append(errors[-1] + multiplicity - 1)
    return hist, errors


def contacts(terms, limit):
    hist, errors = recount(terms, limit)
    previous = 0
    for x in terms:
        need(errors[x - 1] == errors[x] == 0, f"contact at {x}")
        need(hist[x] == 1, f"representation at {x}")
        need(sum(hist[previous + 1:x]) == x - previous - 1, f"open gap to {x}")
        previous = x
    need(min(errors) >= 0, "negative excess")
    return errors


def covers(terms, errors):
    for power in range(3, 16):
        bound = 2 ** power
        prefix = [x for x in terms if x <= bound]
        peak = max(errors[:2 * bound + 1])
        for period in (1, 2, 3, 7, 17, 257, 2793, 21273):
            for width in sorted({1, max(1, period // 8), period}):
                for start in (0, period // 3, period - 1):
                    selected = [x for x in prefix if (x - start) % period < width]
                    intervals = {((x - start) // period + (y - start) // period)
                                 for x, y in combinations_with_replacement(selected, 2)}
                    n = len(selected)
                    need(n * (n + 1) <= 2 * len(intervals) * (2 * width - 1 + peak),
                         f"cover {bound} {period} {width} {start}")


def radial(terms, width, radius):
    from fractions import Fraction
    last = max(terms)
    hist, errors = recount(terms, 2 * last)
    q = radius ** 2
    tail = Fraction(1, 1 - q)
    n = len(errors)
    u = errors[-1] - 1
    energy = sum(e * e * q ** k for k, e in enumerate(errors))
    energy += q ** n * (u*u*tail - 2*u*q*tail**2 + q*(1+q)*tail**3)
    support = [0] + terms
    counts = [sum(b <= x < b + width for b in support) for x in range(last + width)]
    mass = sum(a*a*q**i for i, a in enumerate(counts))
    f = sum(q**b for b in support)
    w = sum(q**i for i in range(width))
    return f, w, mass, tail, energy


def compare_radii(terms, width, r, s, t):
    f, w, m, a, e = radial(terms, width, r)
    g, v, k, b, d = radial(terms, width, s)
    bound = (5 * width**2 * (r-s) * (a+b) + 2*t*(w+v)
             + width**2/t*(f+g) + 4/t*(e+d))
    need(f*w-g*v <= m-k <= bound, f"radial comparison {width} {r} {s} {t}")


def spectral(terms, x, sign):
    from fractions import Fraction as Q
    r = 1 - Q(1, x)
    z = sign * r
    a = [0] + terms
    f = sum(z**b for b in a)
    d = sum((z*z)**b for b in a)
    _, errors = recount(terms, 2 * max(a))
    n = len(errors)
    h = sum(e*z**k for k, e in enumerate(errors))
    h += z**n * ((errors[-1]-1)/(1-z) - z/(1-z)**2)
    need(f*f + d == 2/(1-z) + 2*(1-z)*h, f"spectral identity {terms} {x} {sign}")
    need(f*f <= 2/abs(1-z) + 2*abs(1-z)*abs(h) + d, f"peak inequality {x}")


def probe_radii():
    from fractions import Fraction as Q
    for terms in (list(REFERENCE), [1, 4, 10, 19, 31], list(range(1, 22))):
        for x in (2, 13, 4096):
            for sign in (-1, 1):
                spectral(terms, x, sign)
        for width in (0, 1, 4, 16):
            for r, s in ((Q(7, 8), Q(3, 4)), (Q(99, 100), Q(98, 100)),
                         (Q(9999, 10000), Q(98, 100))):
                for t in (Q(1, 8), Q(2), Q(11)):
                    compare_radii(terms, width, r, s, t)


def fixed_product(u, v):
    a, b = u
    c, d = v
    return (a*c-b*d)//UNIT, (b*c+a*d)//UNIT


def fixed_power(n, powers):
    value = (UNIT, 0)
    while n:
        bit = n & -n
        value = fixed_product(value, powers[bit.bit_length()-1])
        n -= bit
    return value


def enclosure(terms, x, m, limit, packed=False):
    den = x*(m*m+1)
    re, im = (x-1)*(m*m-1), (x-1)*2*m
    need(re*re + im*im == (x-1)**2 * (m*m+1)**2, "wrong radial distance")
    distance = (den-re)**2 + im**2
    need(den**80 <= x**69 * distance**40 and x**31 * distance**40 <= den**80,
         "frequency outside band")
    if not packed:
        need(den**2 <= 2**33 * distance and 2**17 * distance <= den**2, "initial band")
    need((5*limit)**2 < UNIT, "rounding regime")
    powers = [(UNIT*re//den, UNIT*im//den)]
    for _ in range(1, limit.bit_length()):
        powers.append(fixed_product(powers[-1], powers[-1]))
    a, b = UNIT, 0
    prev = 0
    for n in terms:
        need(prev < n <= limit, "support order")
        u, v = fixed_power(n, powers)
        a += u
        b += v
        prev = n
    u, v = fixed_power(limit, powers)
    tail = x * (isqrt(u*u + v*v) + 1 + 5*limit)
    if packed:
        need(limit >= 2*x and x <= 2**26, "block-tail regime")
        p, q = fixed_power(x, powers)
        gap = UNIT - (isqrt(p*p + q*q) + 1 + 5*x)
        need(gap > 0, "geometric ratio")
        block = 1 + isqrt(2*x)
        bound = (isqrt(u*u + v*v) + 1 + 5*limit)*block*UNIT//gap + 1
        tail = min(tail, bound)
    error = tail + 5*limit*len(terms)
    size = isqrt(a*a + b*b)
    return (size-error)//UNIT, (size+error)//UNIT + 1


def peak_at_scale(terms, required):
    low, high = enclosure(terms, SCALE, 889, CUTOFF)
    need(low > 0 and low**2 >= required, f"peak {low} below squared target {required}")
    return low, high


def smooth(sum_free, limit=CUTOFF):
    k = 1
    while True:
        u = 355*(1000*k + 854)**2
        v = 904*10**6
        b = 3*(u//(3*v))+1 if sum_free else (2*u+v)//(2*v)
        if b > limit:
            break
        yield b
        k += 1


def residual_check(x, m, lower, control):
    # At our rational point, |1-z| is at least the imaginary part of z.
    den = x*(m*m+1)
    im = (x-1)*2*m
    pole = (2*den + im - 1)//im
    need(lower**2 > pole and (lower**2-pole)**8 >= x**7, "residual below target")
    need((control**2+pole)**8 < x**7, "control residual too large")


def test_peak():
    prefix = greedy(CUTOFF)
    lo, hi = peak_at_scale(prefix, 2**17)
    print("prefix sha256", hashlib.sha256(json.dumps(prefix).encode()).hexdigest())
    print(f"Rosen modulus in [{lo}, {hi}], lower margin squared {lo**2-2**17}")
    for congruence in (False, True):
        cl, ch = enclosure(sorted(set(smooth(congruence))), SCALE, 889, CUTOFF)
        need(ch**2 < 2**17, f"unexpected control peak {congruence}")
        print(f"control 1mod3={congruence} modulus in [{cl}, {ch}]")
    stats = dict(cutoff=CUTOFF, length=len(prefix), low=lo, high=hi)
    for j in (20, 21, 22):
        x = 2**j
        left, right = enclosure(prefix, x, 889, CUTOFF, True)
        need(left > 0 and left**16 >= x**7, f"moving peak at {x}, lower {left}")
        stats[f"floor{j}"] = left
        ceilings = []
        for congruence in (False, True):
            control = sorted(set(smooth(congruence)))
            _, top = enclosure(control, x, 889, CUTOFF, True)
            need(top**16 < x**7, f"control peak at {x}")
            ceilings.append(top)
        residual_check(x, 889, left, max(ceilings))
        print(f"X=2^{j}, |F| in [{left}, {right}], controls at most {ceilings}")
    return stats


def triangular(terms):
    for i, first in enumerate(terms):
        for j in range(i+1, len(terms)):
            span = terms[j] - first
            if span >= first:
                break
            need(2*span >= (j-i)*(j-i+1), f"triangular span {i} to {j}")


def main():
    if "--plant-threshold" in sys.argv:
        peak_at_scale(list(range(1, 1025)), 2**30)
        raise SystemExit("missed planted threshold")
    if "--plant" in sys.argv:
        contacts([1, 2] + list(REFERENCE[2:]), REFERENCE[-1])
        raise SystemExit("missed planted contact")
    if "--self-test" in sys.argv:
        sample = list(REFERENCE)
        try:
            contacts([1, 2] + sample[2:], sample[-1])
        except SystemExit as error:
            if error.code != 10:
                raise
        else:
            raise SystemExit("missed planted contact")
        contacts(sample, sample[-1])
        reference = list(range(1, 1025))
        try:
            peak_at_scale(reference, 2**30)
        except SystemExit as error:
            if error.code != 10:
                raise
        else:
            raise SystemExit("missed planted threshold")
        peak_at_scale(reference, 2**17)
        print("CONTROL_OK")
        return
    terms = greedy(LIMIT)
    need(tuple(terms[:len(REFERENCE)]) == REFERENCE, "reference prefix")
    errors = contacts(terms, LIMIT)
    covers(terms, errors)
    triangular(terms)
    probe_radii()
    stats = dict(limit=LIMIT, terms=len(terms), peak=max(errors))
    stats.update(test_peak())
    print(json.dumps(stats, sort_keys=True))
    print(f"max E / limit = {max(errors)}/{LIMIT} = {max(errors) / LIMIT:.9f}")
    print("terms sha256", hashlib.sha256(json.dumps(terms).encode()).hexdigest())
    if "--constants" in sys.argv:
        path = Path(__file__)
        manifest = {"script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                    "constants": {key: str(value) for key, value in stats.items()}}
        path.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
