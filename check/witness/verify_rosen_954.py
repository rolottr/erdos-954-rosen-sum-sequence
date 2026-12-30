#!/usr/bin/env python3
"""Gate-0 exact integer/rational verifier for Erdős Problem #954.

Checks integer inequalities in Python 3. Control generation and displayed ratios use floats.
  1. From-scratch generation of Rosen's sequence (Erdos954.rosen) to X = 100,000,
     verifying exact greedy identities E(x) >= 0, E(a_k) = E(a_k - 1) = 0, r_+(a_k) = 0
     and prefix agreement with rosen_1e8_terms.txt.
  2. Exact two-pointer replay & witness certification on all 15,951 terms of Rosen <= 10^8:
     - exact checkpoint identities E(a_k) = E(a_k - 1) = 0, r_+(a_k) = 0 across 33 indices
     - exact peak witness E(94,555,728) = 46,462 (> 4.778 sqrt(x), > 471.0 x^{1/4})
     - exact Dominik-O22 gap witness G = 785,351 at a_15531 = 94,246,245 (> 8.095 a_k^{5/8})
     - exact Dominik-O22 close-pair count CP(10^8, sqrt(10^8)) = 193,345 (= 19.3345 sqrt(10^8))
     - exact cluster-desert gap quantiles in [2^25, 2^26) and modular uniformity mod 2, 3.
  3. From-scratch exact verification of the anti-illusion control CTRL_POS_SUMFREE
     to X = 100,000 (100% sum-free, E(x) >= 0 for all x >= 50, E(x) <= 4 x^{1/4}, E(b_k) > 0
     for all b_k >= 100), illustrating finite behavior only.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import math
import os
import sys
from fractions import Fraction

VIOLATION_EXIT_CODE = 10


class ViolationError(Exception):
    def __init__(self, tag: str, message: str) -> None:
        super().__init__(message)
        self.tag = tag
        self.message = message


def fail(tag: str, message: str) -> None:
    raise ViolationError(tag, message)


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_terms(path: str) -> list[int]:
    terms: list[int] = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if s:
                terms.append(int(s))
    return terms


def exact_pair_count_and_rplus(terms: list[int], x: int) -> tuple[int, int]:
    """Compute exact Erdos954.solutionCount(x) and r_+(x) in O(K) exact integer arithmetic.

    Counts pairs (i, j) with 0 <= i <= j, j >= 1, a_i + a_j <= x, where a_0 = 0
    and terms = [a_1, a_2, ...] is strictly increasing.
    """
    n_le_x = bisect.bisect_right(terms, x)
    # i = 0 pairs: (0, j) with 1 <= j and a_j <= x -> count = n_le_x
    total = n_le_x
    r_plus_x = 0

    # Positive pairs 1 <= i <= j with a_i + a_j <= x via two-pointer
    right = n_le_x - 1
    for i in range(n_le_x):
        ai = terms[i]
        while right >= i and ai + terms[right] > x:
            right -= 1
        if right < i:
            break
        total += right - i + 1
        if ai + terms[right] == x:
            r_plus_x += 1
    return total, r_plus_x


def verify_rosen_local(x_local: int, ref_terms: list[int]) -> dict[str, int]:
    """Generate Rosen from scratch to x_local and check all greedy identities."""
    r = [0] * (x_local + 1)
    a: list[int] = []
    e_val = 0
    max_e = 0
    max_e_x = 0
    max_gap = 0
    checkpoints: dict[int, tuple[int, int, int, int, int]] = {}
    next10 = 10

    for x in range(1, x_local + 1):
        rx = r[x]
        e_prev = e_val
        e_val += rx - 1
        if e_val < 0:
            if e_val != -1:
                fail("local_e_jump", f"x={x}: expected E=-1 before add, got {e_val}")
            if e_prev != 0:
                fail("local_e_akm1", f"x={x}: expected E(a_k-1)=0, got {e_prev}")
            if rx != 0:
                fail("local_sumfree", f"x={x}: expected r_+(a_k)=0, got {rx}")
            e_val = 0
            if a:
                g = x - a[-1]
                if g > max_gap:
                    max_gap = g
            a.append(x)
            for b in a:
                s = b + x
                if s > x_local:
                    break
                r[s] += 1
        if e_val < 0:
            fail("local_e_nonneg", f"x={x}: E(x)={e_val} < 0")
        if e_val > max_e:
            max_e = e_val
            max_e_x = x
        if x == next10:
            checkpoints[x] = (len(a), a[-1], e_val, max_e, max_gap)
            next10 *= 10

    expected_head = [1, 3, 5, 9, 13, 17, 24, 31, 38, 45]
    if a[:10] != expected_head:
        fail("local_head_mismatch", f"first 10 terms {a[:10]} != {expected_head}")
    if len(ref_terms) < len(a) or ref_terms[: len(a)] != a:
        fail("local_prefix_mismatch", f"local Rosen up to {x_local} disagrees with rosen_1e8_terms.txt")

    if checkpoints.get(100000) != (504, 98969, 91, 273, 2805):
        fail("local_ckpt_1e5", f"10^5 checkpoint mismatch: {checkpoints.get(100000)}")

    return {
        "x_local": x_local,
        "a_count_1e5": len(a),
        "last_1e5": a[-1],
        "max_e_1e5": max_e,
        "max_e_x_1e5": max_e_x,
        "max_gap_1e5": max_gap,
    }


def verify_rosen_1e8_witnesses(
    terms: list[int],
    gap_ratio_num: int = 8095,
    gap_ratio_den: int = 1000,
    peak_sqrt_num: int = 4778,
    peak_sqrt_den: int = 1000,
    peak_qtr_num: int = 471000,
    peak_qtr_den: int = 1000,
    cp_ratio_num: int = 19334,
    cp_ratio_den: int = 1000,
) -> dict[str, int | str]:
    """Check selected values on the supplied prefix through 10^8."""
    x_max = 100_000_000
    k_count = len(terms)
    if k_count != 15951:
        fail("count_1e8", f"expected 15951 terms <= 10^8, got {k_count}")

    # Strict monotonicity & range check
    prev = 0
    for idx, val in enumerate(terms, start=1):
        if val <= prev or val > x_max:
            fail("monotonicity", f"term k={idx} value={val} violates 0 < prev={prev} < val <= {x_max}")
        prev = val

    if terms[-1] != 99_434_588:
        fail("last_term_1e8", f"expected a_15951 = 99434588, got {terms[-1]}")

    # 33 deterministic checkpoint indices spanning k=1..15951
    ckpt_indices = sorted(
        set(
            [1, 2, 3, 5, 10, 25, 50, 100, 250, 504, 1000, 1593, 2000, 3000, 4000,
             5039, 6000, 7500, 9000, 10000, 11500, 13064, 14000, 15000,
             15498, 15499, 15500, 15501, 15800, 15948, 15949, 15950, 15951]
        )
    )
    for k in ckpt_indices:
        ak = terms[k - 1]
        s_ak, r_ak = exact_pair_count_and_rplus(terms, ak)
        s_akm1, _ = exact_pair_count_and_rplus(terms, ak - 1)
        if s_ak != ak:
            fail("rosen_checkpoint_identity", f"k={k}, a_k={ak}: S(a_k)={s_ak} != a_k")
        if s_akm1 != ak - 1:
            fail("rosen_checkpoint_identity", f"k={k}, a_k={ak}: S(a_k-1)={s_akm1} != a_k-1")
        if r_ak != 0:
            fail("rosen_checkpoint_sumfree", f"k={k}, a_k={ak}: r_+(a_k)={r_ak} != 0")

    # Verify E(10^8) == 20,752
    s_1e8, _ = exact_pair_count_and_rplus(terms, x_max)
    e_1e8 = s_1e8 - x_max
    if e_1e8 != 20752:
        fail("e_at_1e8", f"expected E(10^8)=20752, got {e_1e8}")

    # Verify exact peak witness x = 94,555,728
    x_peak = 94_555_728
    s_peak, _ = exact_pair_count_and_rplus(terms, x_peak)
    e_peak = s_peak - x_peak
    if e_peak != 46462:
        fail("peak_e_exact", f"expected E({x_peak})=46462, got {e_peak}")
    # Exact integer check: e_peak / sqrt(x_peak) >= peak_sqrt_num / peak_sqrt_den
    if (e_peak ** 2) * (peak_sqrt_den ** 2) < (peak_sqrt_num ** 2) * x_peak:
        fail(
            "peak_sqrt_bound",
            f"E({x_peak})={e_peak} fails E/sqrt(x) >= {peak_sqrt_num}/{peak_sqrt_den}",
        )
    # Exact integer check: e_peak / x_peak^{1/4} >= peak_qtr_num / peak_qtr_den
    if (e_peak ** 4) * (peak_qtr_den ** 4) < (peak_qtr_num ** 4) * x_peak:
        fail(
            "peak_qtr_bound",
            f"E({x_peak})={e_peak} fails E/x^(1/4) >= {peak_qtr_num}/{peak_qtr_den}",
        )

    # Exact Dominik-O22 gap criterion across all terms <= 10^8
    max_gap = 0
    max_gap_k = 0
    max_gap_ak = 0
    for idx in range(k_count - 1):
        g = terms[idx + 1] - terms[idx]
        if g > max_gap:
            max_gap = g
            max_gap_k = idx + 1
            max_gap_ak = terms[idx]
    if max_gap != 785351 or max_gap_ak != 94_246_245:
        fail("max_gap_1e8", f"expected max_gap=785351 at 94246245, got {max_gap} at {max_gap_ak}")
    # Exact integer check: max_gap / max_gap_ak^{5/8} >= gap_ratio_num / gap_ratio_den
    if (max_gap ** 8) * (gap_ratio_den ** 8) < (gap_ratio_num ** 8) * (max_gap_ak ** 5):
        fail(
            "dominik_gap_ratio",
            f"max_gap={max_gap} at a_k={max_gap_ak} fails G/a_k^(5/8) >= {gap_ratio_num}/{gap_ratio_den}",
        )

    # Exact Dominik-O22 close-pair count: #{(i < j) : a_j <= 10^8, a_j - a_i <= sqrt(10^8) = 10000}
    h_sqrt = math.isqrt(x_max)
    if h_sqrt * h_sqrt != x_max:
        fail("sqrt_exact", f"expected exact square {x_max}")
    cp_count = 0
    rt = 0
    for i in range(k_count):
        ai = terms[i]
        while rt < k_count and terms[rt] - ai <= h_sqrt:
            rt += 1
        cp_count += rt - i - 1
    if cp_count != 193345:
        fail("close_pairs_1e8", f"expected CP(10^8)=193345, got {cp_count}")
    if cp_count * cp_ratio_den < cp_ratio_num * h_sqrt:
        fail(
            "dominik_cp_ratio",
            f"CP(10^8)={cp_count} fails CP/sqrt(X) >= {cp_ratio_num}/{cp_ratio_den}",
        )

    # Cluster-desert gap quantiles in octave j=25 [2^25, 2^26)
    lo25 = bisect.bisect_left(terms, 1 << 25)
    hi25 = bisect.bisect_left(terms, 1 << 26)
    gaps25 = sorted(terms[i + 1] - terms[i] for i in range(lo25, hi25 - 1))
    med_g25 = gaps25[len(gaps25) // 2]
    p90_g25 = gaps25[(len(gaps25) * 9) // 10]
    max_g25 = gaps25[-1]
    top5_cnt = max(1, len(gaps25) // 20)
    top5_frac = Fraction(sum(gaps25[-top5_cnt:]), sum(gaps25))
    if top5_frac < Fraction(989, 1000):
        fail("top5_gap_share", f"j=25 top-5% gap length fraction {float(top5_frac):.6f} < 0.989")

    # Modular uniformity mod 2 and mod 3 across all 15,951 terms
    mod2_0 = sum(1 for v in terms if v % 2 == 0)
    mod2_1 = k_count - mod2_0
    if abs(2 * mod2_0 - k_count) * 100 > k_count:  # within 0.5% of 0.5
        fail("mod2_uniformity", f"mod 2 counts ({mod2_0}, {mod2_1}) deviate >0.5% from uniform")
    mod3 = [sum(1 for v in terms if v % 3 == r0) for r0 in range(3)]
    for r0, c in enumerate(mod3):
        if abs(3 * c - k_count) * 100 > 3 * k_count:  # within 1.0% of 1/3
            fail("mod3_uniformity", f"mod 3 residue {r0} count {c}/{k_count} deviates >1%")

    return {
        "k_count_1e8": k_count,
        "last_term_1e8": terms[-1],
        "e_at_1e8": e_1e8,
        "x_peak_1e8": x_peak,
        "s_peak_1e8": s_peak,
        "e_peak_1e8": e_peak,
        "e_peak_over_sqrt_str": f"{e_peak / math.sqrt(x_peak):.4f}",
        "e_peak_over_qtr_str": f"{e_peak / (x_peak ** 0.25):.2f}",
        "max_gap_1e8": max_gap,
        "max_gap_k_1e8": max_gap_k,
        "max_gap_ak_1e8": max_gap_ak,
        "max_gap_over_58_str": f"{max_gap / (max_gap_ak ** 0.625):.4f}",
        "close_pairs_1e8": cp_count,
        "close_pairs_over_sqrt_str": f"{cp_count / h_sqrt:.4f}",
        "j25_med_gap": med_g25,
        "j25_p90_gap": p90_g25,
        "j25_max_gap": max_g25,
        "j25_top5_pct_str": f"{100.0 * float(top5_frac):.2f}%",
        "mod2_even_1e8": mod2_0,
        "mod2_odd_1e8": mod2_1,
        "mod3_r0_1e8": mod3[0],
        "mod3_r1_1e8": mod3[1],
        "mod3_r2_1e8": mod3[2],
        "checkpoints_verified": len(ckpt_indices),
    }


def verify_pos_sumfree_control(
    x_ctrl: int = 100_000,
    bound_num: int = 4,
    bound_den: int = 1,
) -> dict[str, int | str]:
    """From-scratch verification of CTRL_POS_SUMFREE up to x_ctrl.

    Constructs b_k == 1 (mod 3) (100% sum-free), verifying:
      - zero sum-free violations
      - E(x) >= 0 for all 50 <= x <= x_ctrl
      - exact integer bound E(x)^4 * bound_den^4 <= bound_num^4 * x for all 16 <= x <= x_ctrl
      - E(b_k) > 0 for all b_k >= 100 within this finite test.
    """
    c_shift = 1.0 + 1.0 / (2.0 * math.sqrt(2.0))
    alpha = 1.6
    b: list[int] = []
    last = 0
    k = 1
    while True:
        kf = k + c_shift - 0.5 - alpha / math.sqrt(k + 1.0)
        if kf < 0.5:
            kf = 0.5
        base = (math.pi / 8.0) * kf * kf
        v = 3 * int(math.floor(base / 3.0)) + 1
        if v <= last:
            v = last + 3
        if v > x_ctrl:
            break
        b.append(v)
        last = v
        k += 1

    r = [0] * (x_ctrl + 1)
    in_b = [0] * (x_ctrl + 1)
    for v in b:
        in_b[v] = 1
    for i, bi in enumerate(b):
        if 2 * bi > x_ctrl:
            break
        for j in range(i, len(b)):
            s = bi + b[j]
            if s > x_ctrl:
                break
            r[s] += 1
            if in_b[s]:
                fail("ctrl_sumfree", f"sum-free violation at {bi} + {b[j]} = {s}")

    e_val = 0
    min_e_ge50 = 10 ** 18
    max_e = 0
    max_ratio = 0.0
    min_e_on_b_ge100 = 10 ** 18
    b_ge100_cnt = 0
    bn4 = bound_num ** 4
    bd4 = bound_den ** 4

    for x in range(1, x_ctrl + 1):
        e_val += r[x] + in_b[x] - 1
        if x >= 50:
            if e_val < min_e_ge50:
                min_e_ge50 = e_val
            if e_val < 0:
                fail("ctrl_nonneg_ge50", f"x={x}: E(x)={e_val} < 0")
        if x >= 16:
            if e_val > max_e:
                max_e = e_val
            rat = abs(e_val) / (x ** 0.25)
            if rat > max_ratio:
                max_ratio = rat
            if (e_val ** 4) * bd4 > bn4 * x:
                fail(
                    "ctrl_upper_bound",
                    f"x={x}: E(x)={e_val} exceeds ({bound_num}/{bound_den})*x^(1/4) (ratio={rat:.4f})",
                )
        if in_b[x] and x >= 100:
            b_ge100_cnt += 1
            if e_val < min_e_on_b_ge100:
                min_e_on_b_ge100 = e_val
            if e_val <= 0:
                fail("ctrl_unpinned", f"b_k={x}: expected E(b_k)>0, got {e_val}")

    return {
        "ctrl_x_max": x_ctrl,
        "ctrl_k_count": len(b),
        "ctrl_min_e_ge50": min_e_ge50,
        "ctrl_max_e": max_e,
        "ctrl_max_e_over_qtr_str": f"{max_ratio:.4f}",
        "ctrl_min_e_on_b_ge100": min_e_on_b_ge100,
        "ctrl_b_ge100_count": b_ge100_cnt,
    }


def run_all_checks(terms_path: str) -> dict[str, int | str]:
    terms = load_terms(terms_path)
    terms_sha = sha256_file(terms_path)
    res_local = verify_rosen_local(100_000, terms)
    res_1e8 = verify_rosen_1e8_witnesses(terms)
    res_ctrl = verify_pos_sumfree_control(100_000)

    out: dict[str, int | str] = {
        "ROSEN_TERMS_1E8_SHA256_PREFIX": terms_sha[:16],
        "ROSEN_LOCAL_X": res_local["x_local"],
        "ROSEN_A_1E5": res_local["a_count_1e5"],
        "ROSEN_MAX_E_1E5": res_local["max_e_1e5"],
        "ROSEN_MAX_GAP_1E5": res_local["max_gap_1e5"],
        "ROSEN_A_1E8": res_1e8["k_count_1e8"],
        "ROSEN_LAST_TERM_1E8": res_1e8["last_term_1e8"],
        "ROSEN_E_AT_1E8": res_1e8["e_at_1e8"],
        "ROSEN_X_PEAK_1E8": res_1e8["x_peak_1e8"],
        "ROSEN_E_PEAK_1E8": res_1e8["e_peak_1e8"],
        "ROSEN_E_PEAK_OVER_SQRT": res_1e8["e_peak_over_sqrt_str"],
        "ROSEN_E_PEAK_OVER_QTR": res_1e8["e_peak_over_qtr_str"],
        "ROSEN_MAX_GAP_1E8": res_1e8["max_gap_1e8"],
        "ROSEN_MAX_GAP_AK_1E8": res_1e8["max_gap_ak_1e8"],
        "ROSEN_MAX_GAP_OVER_58": res_1e8["max_gap_over_58_str"],
        "ROSEN_CLOSE_PAIRS_1E8": res_1e8["close_pairs_1e8"],
        "ROSEN_CLOSE_PAIRS_OVER_SQRT": res_1e8["close_pairs_over_sqrt_str"],
        "ROSEN_J25_MED_GAP": res_1e8["j25_med_gap"],
        "ROSEN_J25_P90_GAP": res_1e8["j25_p90_gap"],
        "ROSEN_J25_MAX_GAP": res_1e8["j25_max_gap"],
        "ROSEN_J25_TOP5_GAP_SHARE": res_1e8["j25_top5_pct_str"],
        "ROSEN_MOD2_EVEN_1E8": res_1e8["mod2_even_1e8"],
        "ROSEN_MOD2_ODD_1E8": res_1e8["mod2_odd_1e8"],
        "ROSEN_MOD3_R0_1E8": res_1e8["mod3_r0_1e8"],
        "ROSEN_MOD3_R1_1E8": res_1e8["mod3_r1_1e8"],
        "ROSEN_MOD3_R2_1E8": res_1e8["mod3_r2_1e8"],
        "ROSEN_CHECKPOINTS_VERIFIED": res_1e8["checkpoints_verified"],
        "CTRL_POS_SF_X": res_ctrl["ctrl_x_max"],
        "CTRL_POS_SF_K": res_ctrl["ctrl_k_count"],
        "CTRL_POS_SF_MIN_E_GE50": res_ctrl["ctrl_min_e_ge50"],
        "CTRL_POS_SF_MAX_E": res_ctrl["ctrl_max_e"],
        "CTRL_POS_SF_MAX_E_OVER_QTR": res_ctrl["ctrl_max_e_over_qtr_str"],
        "CTRL_POS_SF_MIN_E_ON_B_GE100": res_ctrl["ctrl_min_e_on_b_ge100"],
    }
    return out


def run_self_test(terms_path: str) -> int:
    """Direction-aware planted-failure + positive-control self-test on REAL verifier functions."""
    terms = load_terms(terms_path)

    # Planted failure 1: tighten universal upper bound on CTRL_POS_SUMFREE from 4*x^{1/4} down to 2*x^{1/4}
    caught_1 = False
    try:
        verify_pos_sumfree_control(x_ctrl=20_000, bound_num=2, bound_den=1)
    except ViolationError as exc:
        if exc.tag == "ctrl_upper_bound":
            print(f"SELF_TEST_CAUGHT_1 VIOLATION: {exc.tag}: {exc.message}")
            caught_1 = True
        else:
            print(f"SELF_TEST_UNEXPECTED_TAG_1: {exc.tag}")
            return 1
    if not caught_1:
        print("SELF_TEST_ERROR: planted tightening of CTRL_POS_SUMFREE bound did not fail")
        return 1

    # Planted failure 2: corrupt witness term a_15499 by +1
    corrupted = list(terms)
    corrupted[15498] += 1
    caught_2 = False
    try:
        verify_rosen_1e8_witnesses(corrupted)
    except ViolationError as exc:
        if exc.tag == "rosen_checkpoint_identity":
            print(f"SELF_TEST_CAUGHT_2 VIOLATION: {exc.tag}: {exc.message}")
            caught_2 = True
        else:
            print(f"SELF_TEST_UNEXPECTED_TAG_2: {exc.tag}")
            return 1
    if not caught_2:
        print("SELF_TEST_ERROR: planted term corruption did not fail")
        return 1

    # Planted failure 3: demand unattainable Dominik gap ratio 9.0 at 10^8 (observed ratio about 8.1498)
    caught_3 = False
    try:
        verify_rosen_1e8_witnesses(terms, gap_ratio_num=9000, gap_ratio_den=1000)
    except ViolationError as exc:
        if exc.tag == "dominik_gap_ratio":
            print(f"SELF_TEST_CAUGHT_3 VIOLATION: {exc.tag}: {exc.message}")
            caught_3 = True
        else:
            print(f"SELF_TEST_UNEXPECTED_TAG_3: {exc.tag}")
            return 1
    if not caught_3:
        print("SELF_TEST_ERROR: planted unattainable gap threshold did not fail")
        return 1

    # Positive control: restore original inputs & bounds
    run_all_checks(terms_path)
    print("CONTROL_OK")
    return 0


def run_planted_case(terms_path: str, case: str) -> int:
    """Invoke a single planted violation so a caller observes direct exit code 10 + VIOLATION:."""
    terms = load_terms(terms_path)
    try:
        if case == "ctrl_bound":
            verify_pos_sumfree_control(x_ctrl=20_000, bound_num=2, bound_den=1)
        elif case == "corrupt_term":
            bad = list(terms)
            bad[15498] += 1
            verify_rosen_1e8_witnesses(bad)
        elif case == "gap_threshold":
            verify_rosen_1e8_witnesses(terms, gap_ratio_num=9000, gap_ratio_den=1000)
        else:
            print(f"Unknown planted case: {case}", file=sys.stderr)
            return 2
    except ViolationError as exc:
        print(f"VIOLATION: {exc.tag}: {exc.message}")
        return VIOLATION_EXIT_CODE
    print("ERROR: planted case unexpectedly passed")
    return 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Gate-0 exact verifier for Erdős #954")
    base_dir = os.path.dirname(os.path.abspath(__file__))
    parser.add_argument(
        "--terms",
        default=os.path.join(base_dir, "rosen_1e8_terms.txt"),
        help="Path to rosen_1e8_terms.txt",
    )
    parser.add_argument(
        "--write-constants",
        default="",
        help="Write single-source-of-truth constants.json to this path",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run direction-aware planted-failure + positive-control self-test",
    )
    parser.add_argument(
        "--plant",
        choices=["ctrl_bound", "corrupt_term", "gap_threshold"],
        default="",
        help="Run a single planted violation expecting exit code 10 + VIOLATION:",
    )
    args = parser.parse_args()

    if args.plant:
        return run_planted_case(args.terms, args.plant)
    if args.self_test:
        return run_self_test(args.terms)

    try:
        consts = run_all_checks(args.terms)
    except ViolationError as exc:
        print(f"VIOLATION: {exc.tag}: {exc.message}")
        return VIOLATION_EXIT_CODE

    print("ROSEN_954_GATE0_VERIFIER: ALL EXACT INTEGER CHECKS PASSED")
    print(
        f"  Local from-scratch X={consts['ROSEN_LOCAL_X']}: "
        f"A={consts['ROSEN_A_1E5']}, maxE={consts['ROSEN_MAX_E_1E5']}, maxGap={consts['ROSEN_MAX_GAP_1E5']}"
    )
    print(
        f"  1e8 Witness Replay (K={consts['ROSEN_A_1E8']}, {consts['ROSEN_CHECKPOINTS_VERIFIED']} checkpoints exact): "
        f"E(10^8)={consts['ROSEN_E_AT_1E8']}, E({consts['ROSEN_X_PEAK_1E8']})={consts['ROSEN_E_PEAK_1E8']} "
        f"({consts['ROSEN_E_PEAK_OVER_SQRT']}*sqrt(x), {consts['ROSEN_E_PEAK_OVER_QTR']}*x^(1/4))"
    )
    print(
        f"  Dominik-O22 Criteria at 1e8: maxGap={consts['ROSEN_MAX_GAP_1E8']} at a_k={consts['ROSEN_MAX_GAP_AK_1E8']} "
        f"({consts['ROSEN_MAX_GAP_OVER_58']}*a_k^(5/8)), ClosePairs(sqrt)={consts['ROSEN_CLOSE_PAIRS_1E8']} "
        f"({consts['ROSEN_CLOSE_PAIRS_OVER_SQRT']}*sqrt(X))"
    )
    print(
        f"  Octave j=25 Gap Desert: medG={consts['ROSEN_J25_MED_GAP']}, p90G={consts['ROSEN_J25_P90_GAP']}, "
        f"maxG={consts['ROSEN_J25_MAX_GAP']}, top-5% length share={consts['ROSEN_J25_TOP5_GAP_SHARE']}"
    )
    print(
        f"  Anti-illusion CTRL_POS_SUMFREE (X={consts['CTRL_POS_SF_X']}, K={consts['CTRL_POS_SF_K']}, 100% sum-free): "
        f"minE(x>=50)={consts['CTRL_POS_SF_MIN_E_GE50']}, maxE={consts['CTRL_POS_SF_MAX_E']} "
        f"({consts['CTRL_POS_SF_MAX_E_OVER_QTR']}*x^(1/4)), minE(b_k>=100)={consts['CTRL_POS_SF_MIN_E_ON_B_GE100']}"
    )
    print("RESULT: PASS")

    if args.write_constants:
        script_path = os.path.abspath(__file__)
        payload = {
            "script": os.path.basename(script_path),
            "script_sha256": sha256_file(script_path),
            "constants": {k: str(v) for k, v in consts.items()},
        }
        with open(args.write_constants, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2, sort_keys=True)
            f.write("\n")
        print(f"WROTE_CONSTANTS: {args.write_constants}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
