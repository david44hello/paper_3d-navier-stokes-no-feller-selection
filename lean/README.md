<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000022&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-navier-stokes-no-feller-selection/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: 3D Navier–Stokes Breaks Every Continuous Forecast Below Its Critical Threshold, Even With Noise

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-navier-stokes-no-feller-selection).

This folder proves the four assertions of Theorem 1.1 from results of a preprint of others. The equation is the three-dimensional incompressible Navier–Stokes equation with noise $G(u)\,dW$ on $\mathbb{R}^3$ or on the torus, where $G$ is any globally Lipschitz map from $H$ to the Hilbert–Schmidt operators. For every $0 \le s < 1/2$:

- **(i)** From each point of a prevalent set in $H^s_\sigma$, which does not depend on $G$, there is a continuum of global suitable solutions whose laws are pairwise mutually singular on every initial interval of positive length.
- **(ii)** At each of these points two sequences of smooth data converge to the point, and for each small enough fixed time $t > 0$ some bounded continuous function, which may depend on $t$, has means at time $t$ that differ by at least $1/2$ along them, for all late indices and every choice of suitable solutions. So no selection of suitable solutions is Feller there.
- **Stopped-energy solutions.** On a dense set the same discontinuity holds for all weak solutions with the expected energy inequality at bounded stopping times.
- **Romito's class.** On a dense set the same discontinuity holds for Romito's heat-subtracted solutions with additive noise on the mean-zero torus.

**What is assumed.** The hypotheses are results of the preprint of T. Buckmaster, M. P. Coiculescu and C. Li (Hexagon 2611.00143v1, November 2026) on the unforced equation: the vortex train, its lift, the linear estimates, and a growing mode. They are written out in the statements as seven structures. One of these, `FreeEquation`, also contains two textbook facts, the Calderón–Zygmund inequality and the recovery of the pressure, see [AUDIT_NOTES.md](AUDIT_NOTES.md). Nothing else is assumed. In particular the existence of Brownian motion and of suitable solutions is proved here.

The steps of the paper itself are proved. In particular the background is continued to every larger lifting radius, which the preprint does not print. All proofs use only Lean's three standard axioms.

The one file with open proofs is `NoFellerChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `NoFellerSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `NoFellerChallenge`. The comparator checks that file separately.

The library uses tools from the Lean library of the paper [Unforced 3D Navier–Stokes splits almost every finite-energy flow into infinitely many solutions](https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness) by the same author. The 61 files that it needs are in `NavierStokesPrevalence/`, unchanged from commit `9f02ab3c` of that repository. Two files of the construction of Brownian motion are taken from a public project of R. Degenne and P. Pfaffelhuber; see `../NOTICE`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
