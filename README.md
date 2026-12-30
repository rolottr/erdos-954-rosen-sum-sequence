# A fourth-root lower bound for Rosen’s greedy pair count

**Partial result for [Erdős #954](https://www.erdosproblems.com/954) · Lean 4.34.1 · v0.1.0**

Start with $a_0=0$ and $a_1=1$. Given terms through $a_k$, take the least
nonnegative integer $n$ for which fewer than $n$ pairs with
$0\le i\le j\le k$, $j\ge1$ satisfy $a_i+a_j\le n$. This gives
$0,1,3,5,9,13,17,24,31,38,45,\ldots$.
Let $S(n)$ count the same pairs in the full sequence and put $E(n)=S(n)-n$.
Zero may be the smaller summand, the diagonal counts once, and $(0,0)$ is excluded.

[Quarter.lean](Quarter.lean) proves unconditionally that

$$
\exists^\infty n,\qquad E(n)\ge 10^{-8} n^{1/4}.
$$

Thus $E(n)=o(n^{1/4})$ is impossible. **The main question remains open.**
The lower bound is compatible with $E(n)=O_\varepsilon(n^{1/4+\varepsilon})$
for every positive $\varepsilon$. Neither the stronger error estimate nor
$S(n)/n\to1$ follows here.

## What the proof uses

1. [Contacts](Contacts.lean) proves strict increase, $S(n)\ge n$ and equality at both $a_k$ and $a_k-1$ for positive $k$. The sole representation at $a_k$ uses zero, so the positive terms are sum-free. [LowerBridge](LowerBridge.lean) proves the upstream lower variant.
2. [Fourier](Fourier.lean) writes $F(z)=\sum_k z^{a_k}$ and $H(z)=\sum_n E(n)z^n$. For $|z|<1$ the diagonal correction gives $F(z)^2+F(z^2)=2/(1-z)+2(1-z)H(z)$.
3. [Radial](Radial.lean) compares the windowed identity on two circles at the same angle before averaging. Subtracting the principal terms controls the pole, and Parseval bounds the diagonal and error terms.
4. For each positive integer $W$, put $T=10^6W$ and $r^2=1-1/T^2$ with $r>0$. [Quarter](Quarter.lean) proves $\sum_n E(n)^2r^{2n}>T^3/10^{14}$. If $10^{30} E(n)^4<n$ eventually, the geometric moments contradict this bound. The resulting frequent fourth-power inequality implies the displayed result.
5. [Packing](Packing.lean) gives $2(a_{k+m}-a_k)\ge m(m+1)$ whenever $a_{k+m}-a_k<a_k$. This controls series tails in the finite probes.
6. [Spectrum](Spectrum.lean) gives **conditional** refutations. For fixed $\delta>0$ the moving condition requires arbitrarily large real $X$ and complex $z$ with $1-|z|=1/X$, $X^{-1+\eta+\delta}\le |1-z|\le X^{-1/4-\eta-\delta}$ and $|F(z)|^2\ge X^{1-\eta}$. The residual condition assumes $\eta<1/2$, keeps the radius and upper cutoff, drops the lower cutoff and requires $|F(z)^2-2/(1-z)|\ge X^{1-\eta}/2$. Neither infinite premise is proved.

## Reproduce the checks

Use a clean Linux Git checkout with Bash, Git, GNU coreutils, Python 3.10+
and [elan](https://github.com/leanprover/elan). Run `./verify.sh` at the repository root.
Internet access is needed for the pinned upstream comparison and first-time
dependency downloads. The script checks [SHA256SUMS](SHA256SUMS), scans the
tracked sources, obtains the Mathlib cache if needed, removes this package’s
build output and rebuilds all eight modules with `LEAN_NUM_THREADS=1`.
It runs one `leanchecker` process per module in sequence, then checks every
named theorem and lemma with `#print axioms`. The only allowed dependencies
are `propext`, `Classical.choice` and `Quot.sound`. Dependencies are pinned
in [lake-manifest.json](lake-manifest.json) and are outside the local replay.

[Upstream.lean](Upstream.lean) retains the definitions and three test proofs
from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/954.lean).
[The comparison](scripts/upstream.py) verifies the downloaded SHA-256, changes
the utility import to Mathlib, removes category annotations and converts the
three unproved declarations to definitions of propositions. It compares all
resulting bytes including the adaptation notice. The main and upper statements
carry no proof. Strict increase implies $a_j\ge j$, justifying the cutoff $j\le n$.

### Finite evidence

[Gate-0](scripts/gate.py) reruns both Python suites, compares both constants
files and regenerates all 15,951 positive terms through $10^8$ against the
[term list](check/witness/rosen_1e8_terms.txt). Five planted faults must
exit with code 10 and the expected reason. They change a contact, raise a
spectral threshold, tighten a control bound, corrupt a term and raise the
gap threshold. Restoring the inputs and bounds must pass.

The [spectral probe](check/spectral/probe.md) checks three scales
$X=2^{20},2^{21},2^{22}$ at $\eta=1/8$, $\delta=1/80$.
The [witness suite](check/witness/verify_rosen_954.py) checks 33 contact
indices and finds $E(94{,}555{,}728)=46{,}462$. Integer comparisons certify
thresholds. Floating point is used for one comparison sequence and displayed
ratios. These finite computations are separate from the Lean proofs.

## Earlier work and license

[Dominik-O22](https://github.com/Dominik-O22/erdos954-lean) established
contact equality and conditional criteria. Fourier.lean adapts that project’s
power series, window and Parseval proofs under Apache-2.0.
[PR 8324](https://github.com/google-deepmind/formal-conjectures/pull/8324)
covers strict increase and the lower bound. [Javi Lopez](https://github.com/Javilop/erdos-954-rosen)
credits DavidS416 for the triangular jump. [Prior work](PRIOR_WORK.md)
covers the classical Erdős–Fuchs context, stronger linear upper bounds,
computations, statement audits and the eight checks on 30 December 2026.

Copyright 2026 Nicolas Fernando Martini <nmartini.dev@gmail.com>.
[Apache-2.0](LICENSE) · [Attribution](NOTICE) · [Citation](CITATION.cff)

## Exact proof inventory

The 36 theorems and 85 lemmas below include the three upstream tests.
Names are grouped by module and namespace in source order.

### [Upstream](Upstream.lean) (3)

Namespace `Erdos954`

- **Theorems** `rosen_zero`, `rosen_one`, `rosen_two`

### [Contacts](Contacts.lean) (19)

Namespace `Erdos954.Contacts`

- **Theorems** `mem`, `mono`, `stable`, `minimum`, `before`, `flat`, `insert_le`, `strict`, `lower`, `full`, `predecessor`, `contact_insert`, `at_prev`, `at_term`, `only_zero`, `sum_free`, `mem_window`, `window_card`, `gap`

### [LowerBridge](LowerBridge.lean) (1)

Namespace `Erdos954.Contacts`

- **Theorem** `matches_lower`

### [Packing](Packing.lean) (4)

Namespace `Erdos954.Contacts`

- **Theorems** `local_jump`, `local_span`
- **Lemmas** `size_triangle`, `term_le`

### [Fourier](Fourier.lean) (53)

Namespace `Rosen954`

- **Theorems** `solutionCount_eq`, `le_R`
- **Lemmas** `mem_S`, `mem_P`, `zero_mem`, `one_mem`, `rosen_pos_iff`, `P_mono`

Namespace `Rosen954.Cluster`

- **Theorems** `ident`, `parseval`
- **Lemmas** `mem_Q`, `sum_cc`, `card_Dg`, `sum_dd`, `two_card_P`, `partial_T`, `E_nonneg`, `E_le`, `summable_poly`, `fA_nonneg`, `fA_le_one`, `summable_Ff`, `summable_Hf`, `dd_nonneg`, `dd_le_one`, `Mw_eq`, `Mw_le`, `Mw_nonneg`, `summable_fr`, `hasSum_Mw`, `integral_exp_int`, `norm_exp_mul_I`, `ps_term_bound`, `continuous_ps`, `Esh_nonneg`, `Esh_le`, `FS_hasSum`, `Delta_hasSum`, `ident_S`, `norm_zc`, `ps_eq`, `one_sub_zc_ne`, `norm_coeff`, `norm_coeff_sq`, `sum_cM`, `sum_cD`, `cS_supp`, `sum_cS`, `ps_cM`, `ps_cD`, `ps_cS`, `summable_Esq`, `norm_Sf_le`

### [Radial](Radial.lean) (19)

Namespace `Rosen954.Cluster.Mean`

- **Lemmas** `add`, `sub`, `scale`, `le`

Namespace `Rosen954.Cluster`

- **Theorems** `radial_upper`, `radial_lower`
- **Lemmas** `mean_series`, `mean_mass`, `mean_energy`, `mean_S`, `mean_pole`, `mean_diagonal`, `power_diff`, `smooth_diff`, `young`, `deviation`, `compare_norm`, `mean_loss`, `summable_mass`

### [Quarter](Quarter.lean) (14)

Namespace `Rosen954.Cluster`

- **Theorems** `energy_lower`, `fourth_power`, `quarter_lower`
- **Lemmas** `fr_nonneg`, `fr_mono`, `energy_mono`, `real_F`, `real_bounds`, `w_le`, `w_lower`, `cost_le`, `radius`, `small_correction`, `energy_upper`

### [Spectrum](Spectrum.lean) (8)

Namespace `Rosen954.Cluster`

- **Theorems** `refute_of_residual_peaks`, `refute_of_moving_peaks`
- **Lemmas** `global_bound`, `affine_power`, `norm_error`, `major_F`, `peak`, `diagonal_bound`
