# What to read

This guide explains what the Lean files prove about *3D Navier–Stokes Breaks Every Continuous Forecast Below Its Critical Threshold, Even With Noise* and where to look.

## The short version

1. The main theorems are `prevalent_no_feller` and `romito_dense` in `NoFeller/Main.lean`, and `stopped_dense` in `NoFeller/Assembly.lean`. The definitions they use are in `NoFeller/Defs/Main.lean`. To trust the result, read these files. Lean checks the rest.
2. The theorems have hypotheses. They are results of others, written out in full as structures. The table below names the place of each one. No step of the paper itself is among them.
3. The hypotheses come from one preprint, by Buckmaster, Coiculescu and Li. One of them, `FreeEquation`, also contains two textbook facts, the Calderón–Zygmund inequality and the recovery of the pressure, see [AUDIT_NOTES.md](AUDIT_NOTES.md). There are no other hypotheses. Suitable solutions exist without any hypothesis, and so does Brownian motion.

## The main theorems

| Paper | Lean | Results of others that it uses |
| --- | --- | --- |
| Theorem 1.1 (i): a continuum of suitable solutions with mutually singular laws | `prevalent_no_feller`, first part | the seven of BCL |
| Theorem 1.1 (ii): the separation by at least 1/2, and no selection is Feller | `prevalent_no_feller`, second and third part | the seven of BCL |
| Theorem 1.1, last paragraph, stopped-energy solutions | `stopped_dense` | the seven of BCL |
| Theorem 1.1, last paragraph, Romito's class | `romito_dense` | the seven of BCL |
| Proposition 4.2, first sentence: suitable solutions exist for every datum in $H$ | `suitable_exists`, in `NoFeller/Laws.lean` | none |

The prevalent set in (i) and (ii) is one and the same set. It does not depend on the diffusion, and neither do the two sequences of smooth data. `CLAIM_MAP.tsv` lists every claim with its Lean name.

## The results of others

BCL is T. Buckmaster, M. P. Coiculescu and C. Li, *Non-uniqueness of Leray–Hopf solutions to the unforced three-dimensional Navier–Stokes equations*, Hexagon 2611.00143v1, a preprint of November 2026.

| Hypothesis | Statement | Source |
| --- | --- | --- |
| `Train` | The periodic planar vortex train: a smooth solution of the Navier–Stokes equations on a cylinder, with decay and with the expansion of its mean stream | BCL Section 3, Lemma 3.2, (3.10) to (3.13) |
| `TrainPressure` | The pressure of the train and its decay | BCL Section 3, (3.10) |
| `RawLift` | The train wrapped around a ring of radius $R \ge 2$: a smooth field on $\mathbb{R}^3$, its residual, and its datum | BCL Proposition 5.1, (5.1), (5.2) |
| `FreeResponse` | The linear response in the ring chart, its bounds, and the comparison of the curved with the flat one | BCL Section 6, (6.13), Proposition 6.5 with (6.14), (7.3) |
| `FreeEquation` | The free equation in similarity variables: a solution with bounds that do not depend on the period, and uniqueness | BCL Lemmas 6.1 and 6.2, with the Calderón–Zygmund inequality for second derivatives |
| `FlatInverse` | The right inverse of the flat linearized equation with two adjustable inlets | BCL Sections 7.1 to 7.3, (7.19) |
| `GrowingMode` | Along a sequence of viscosities the background of BCL has a growing mode with exponent in $(0, 1/4)$ | BCL (7.24) and Section 18 |

The comments name the places in BCL. A few fields are not displayed there in exactly this form, see [AUDIT_NOTES.md](AUDIT_NOTES.md).

BCL prints its estimates (7.20) to (7.22) for lifting radii in one range that depends on the viscosity. The paper needs one background at a fixed viscosity for every radius $R \ge R_0$, continuous in $R$. This continuation is the paper's own step. It is the theorem `exists_ray`, and it is proved, not assumed.

What the paper uses from probability theory without proof is proved here, so it is not a hypothesis:

- Brownian motion exists (Wiener): `exists_brownian`, in `NoFeller/Wiener/`. Mathlib has the finite-dimensional laws. Kolmogorov's extension theorem is taken from a public Lean project, the continuity of the paths is proved here.
- The tools from stochastic analysis: optional sampling at first passage times, moment bounds for local martingales and limits of Itô integrals, in `LocalEvent`, `LawsExact` and `LawsLimit`.

## The definitions

- **Domain** (`Dom`). $\mathbb{R}^3$, the torus with unrestricted mean, or the torus with mean zero.
- **The space $H$** (`Dom.H`). The square integrable fields that are orthogonal to all gradients, and to the constants when the mean is zero by convention.
- **The norm of $H^s$** (`Dom.sobNorm`). The $L^2$ norm and the double integral of differences over distances less than one. This is equivalent to the usual norm for $0 \le s < 1$.
- **Diffusion** (`Diffusion`). A globally Lipschitz map from $H$ to the square summable families in $H$, that is, to the Hilbert–Schmidt operators. Zero noise is allowed.
- **Weak and martingale solutions** (`WeakSol`, `MartSol`). As in Section 1.1 of the paper, on some filtered probability space. The Itô integral is described by its brackets, which determine it.
- **The three classes.** Suitable solutions (`MartSol.IsSuitable`), stopped-energy solutions (`WeakSol.IsStopped`), Romito's heat-subtracted solutions (`WeakSol.IsHeatSubtracted`).
- **Law** (`WeakSol.law`). The law of the velocity on $[0, T]$, on the sigma field of the time evaluations.
- **Prevalent** (`Dom.Prevalent`). A Borel set such that some compactly supported probability gives every translate of its complement measure zero (Hunt, Sauer and Yorke).
- **Separated** (`Separated`). The inequality with the gap $1/2$ in (ii).
- **Selection and Feller** (`Selection`, `Selection.FellerAt`). One solution of the class for every datum in $H^s_\sigma$, and continuity at one datum of the mean of every bounded continuous function on $H$ at every positive time. The data converge in $H^s_\sigma$, so this asks for no more than continuity in $H$. For $s > 0$ it asks for less, for $s = 0$ it is the same.

## How the proof is organized

| Step | Main result | Files |
| --- | --- | --- |
| The curved right inverse, uniform in the radius | `FlatInverse.curved_right_inverse` | `Flat` |
| Section 2.1: the background for every radius $R \ge R_0$ | `exists_ray` | `RayExists`, `RayCont`, `RawCont`, `RawSobolev` |
| Sections 2.2 and 2.3: a small positive maximal growth exponent (Proposition 2.1) | `exists_profile_of_ray` | `Spectral` |
| Section 3: one localized trace and different approaches to it (Proposition 3.1) | `prop_3_1` | `Cut` |
| Brownian motion | `exists_brownian` | `Wiener` |
| Section 4: existence and closure of suitable solutions (Proposition 4.2) | `suitable_exists`, `suitable_closure` | `Laws`, `LawsScheme`, `LawsLimit`, `LawsExact` |
| Section 5: the uniform estimate at the singular center | `local_estimate` | `Local`, `LocalEvent`, `LocalPath` |
| Section 6: stopped-energy solutions (Proposition 6.1) | `prop_6_1` | `Stopped` |
| Section 7: every center, prevalence, and the end of the proof | the main theorems | `Center`, `Assembly`, `Final`, `Main` |
| Selections exist, and suitable solutions are stopped-energy solutions | `exists_selection`, `MartSol.IsSuitable.isStopped` | `Final` |
| Romito's class | `Rom.isStopped`, `romito_estimate` | `Romito` |

## Where the Lean proof differs from the paper

1. **Regularity of the backgrounds (Section 2.1).** The paper differentiates the equation in $L^p$. The Lean proof writes the bounded background as a mild solution with an integrable kernel and shows that every bounded mild solution of this kind is smooth, with bounds that depend only on its size.
2. **Crossing the threshold (Section 2.3).** The persistence of eigenvalues along the ray is proved with a maximum principle for a resolvent, without contour integrals. The Volterra equation is solved in a space of functions that are continuous in time and radius together.
3. **Localization (Proposition 3.1).** The divergence is corrected with an explicit antisymmetric potential. The defect is bounded by duality, so no pressure is needed there.
4. **Existence and closure of suitable solutions (Proposition 4.2).** The approximate solutions come from splitting time into small steps. The limit is taken on an ultraproduct of the probability spaces, where the random variables converge at almost every point. Neither Prokhorov's nor Skorokhod's theorem is used.
5. **The noise (Lemma 4.1 and Section 5).** The paper subtracts the stochastic heat convolution. The Lean proof for suitable solutions keeps the noise in the energy inequality and bounds the noise terms at small scales outside an event of small probability.
6. **Stopped-energy solutions (Section 6).** No martingale with values in $H$ is formed. A countable family of tested noise terms is enough.
7. **Romito's class.** The paper repeats the argument of Section 5 for this class. The Lean proof shows that for additive noise every heat-subtracted solution is a stopped-energy solution (`Rom.isStopped`). Proposition 6.1 then applies.

None of these changes a statement of Theorem 1.1.

## What is not here

- Lemma 4.1 and Proposition 5.1 are not stated in their printed form. `local_estimate` and `romito_estimate` are the forms in probability that the main theorem needs.
- The closure in Proposition 4.2 is proved in law, for finitely many observations at finitely many times (`suitable_closure`). The joint realization of the solutions on one probability space, with strong convergence, is not formalized.
- That the supermartingale formulation of Flandoli and Romito is contained in the class of stopped-energy solutions is not formalized.
- The remark after Theorem 1.1 on distinct deterministic solutions at zero noise, and the comparison with Romito's results above the exponent 1/2, are not formalized.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
