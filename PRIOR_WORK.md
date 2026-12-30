# Prior work on Rosen’s sequence

Checked on 30 December 2026. The [corrected problem](https://www.erdosproblems.com/954)
uses zero as the first term. Excluding zero changes the greedy rule.
See [Erdős (1977), p. 71](https://www.renyi.hu/~p_erdos/1977-27.pdf)
and [OEIS A390642](https://oeis.org/A390642) for the positive terms.
The full question remained open in the sources below. This survey makes no priority claim.

## Mathematical context

The [Erdős–Fuchs theorem and the Montgomery–Vaughan refinement](https://mathworld.wolfram.com/Erdos-FuchsTheorem.html)
give the fourth-root obstruction for ordered representations. Here pairs are
unordered, diagonal terms count once and the zero pair is omitted. Converting
to ordered pairs also changes a varying diagonal count. The proof in
[Radial.lean](Radial.lean) estimates its contribution explicitly.
[Inverse Erdős–Fuchs estimates](https://hexagonmath.org/2612.11532v2)
study constraints on gaps under bounds on the discrepancy.

[Issue 1152](https://github.com/1337isnot1337/solved-conjectures/issues/1152)
records earlier window, gap and Laplace-transform arguments.
[Dominik-O22](https://github.com/Dominik-O22/erdos954-lean/tree/0f8896209e58391a9b209720db4155982dcc926e)
credits LordMike for an earlier reduction, establishes contact equality,
obtains an eventual factor of 1.95 and gives two sufficient conditions for
a negative answer involving gaps or close pairs. [Fourier.lean](Fourier.lean)
adapts the power series, window and Parseval portions of that Apache-2.0
project. See [NOTICE](NOTICE) for the exact source files.

[Javi Lopez](https://github.com/Javilop/erdos-954-rosen) gives the uniform
factor $\sqrt{2}$ and credits [DavidS416](https://lefttosolve.com/p/Erdos954.erdos_954/agent.txt),
following jgabel27, for the triangular jump and superadditivity.
[Packing.lean](Packing.lean) proves the short-span form of the jump.
[OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-954-rosen-sequence/proof/)
give a factor of $5/4$. [Yago García-Argüelles](https://github.com/yagogd/erdos-954-lean)
reports that $7/6$ is attained only at 6, with a uniform gap below it elsewhere.
These linear bounds leave both the convergence of the ratio to one and the
conjectured error term unresolved.

## Eight release-day checks

1. [Erdős Ledger](https://erdosledger.com/api/problems/954) lists the overall question as open in its 26 December snapshot and records Dominik-O22’s partial result.
2. [Erdős Problems AI](https://erdosproblems.ai/problems/954) lists it as open. Its [research note](https://erdosproblems.ai/wiki/research/rosen_greedy_sequence) discusses invariants of the greedy rule.
3. [Erdős Problem a Day](https://erdosproblemaday.com/problem/954) lists it as open. Its [corrected assessment](https://erdosproblemaday.com/day/954-rosen-lean-criteria-checked-and-our-report-corrected) describes the scope of the conditional criteria. See [Dominik-O22’s submission](https://erdosproblemaday.com/submission/9v2bpx) and [Lopez’s submission](https://erdosproblemaday.com/submission/h8s78e).
4. [MathMining](https://mathmining.xyz/) lists 954 as open with partial submissions on 30 November and 23 December. Its verification flag for the latter concerns a partial bound.
5. The [Palomar Registry search for 954](https://data.palomar-registry.org/api/v1/results?q=954) returned an unrelated result on van der Waerden numbers. [Rosen](https://data.palomar-registry.org/api/v1/results?q=Rosen) returned none. GitHub searches for Palomar and 954 found no relevant proof. The similarly named palomar.org is a software archive.
6. GitHub repository searches for [erdos-954](https://github.com/search?q=erdos-954&type=repositories), [erdos_954](https://github.com/search?q=erdos_954&type=repositories) and [erdos954](https://github.com/search?q=erdos954&type=repositories) found the projects above, a [lower-bound formalization](https://github.com/dumbjack/erdos-954-rosen-lower-lean), computations through [$10^{10}$](https://github.com/bitterlemma/erdos-954) and [$10^{14}$](https://github.com/cubres/erdos-954-computations), and research infrastructure. Finite data alone cannot settle the asymptotic question.
7. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/954.lean) had the same file as our pin. Open [PR 8324](https://github.com/google-deepmind/formal-conjectures/pull/8324) by alpalbayrak91-boop proves strict increase and the lower variant. Open [PR 8909](https://github.com/google-deepmind/formal-conjectures/pull/8909/files) links an external proof of that lower variant.
8. The [BoltonBailey audits](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/954) judge the main, upper and lower statements faithful. These are statement comparisons. The [open PR search](https://github.com/BoltonBailey/formal-conjectures-ai-review/pulls?q=is%3Apr+is%3Aopen+954) found no match.
