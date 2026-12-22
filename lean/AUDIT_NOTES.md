# Notes on scope

## Results of others

The hypotheses of the main theorems are theorem parameters, not custom axioms. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their sources. BCL is the preprint of T. Buckmaster, M. P. Coiculescu and C. Li, Hexagon 2611.00143v1 (November 2026).

The seven structures describe one and the same construction of BCL. The later ones refer to the earlier ones: the pressure and the lift belong to the given train, the flat right inverse to the given train and response, and the growing mode to the background that is built from all of them.

**What BCL does not display in exactly this form:**

1. **Fields that end in `_fixed`.** One bound for the viscosity serves the derivatives of all orders. BCL says this before Lemma 3.2: "All higher-order versions of the argument therefore hold at fixed parameters, without requiring a new smallness condition for each order". For the lift (`raw_bounded_fixed`) and for the inlet streams (`stream_decay_fixed`) it follows from the proofs there.
2. **`GrowingMode.mode`.** BCL fixes one loss exponent $m_0$. The field is stated for every $m < m_0$, because each smaller one satisfies the same conditions and the formulas of Section 18.3 do not contain it. BCL prints the bound for $w$ and $\alpha$ in (7.24). The field states it for the pair $(f, \alpha)$, which is the radius of the ball in which BCL makes the contraction.
3. **`FreeEquation.solve`.** BCL prints the bound for the Laplacian. The field has it for all second derivatives. The step between them is the Calderón–Zygmund inequality in $L^{11/4}$, a textbook theorem that the paper names itself, before its (7).
4. **`FreeEquation.unique`.** BCL proves uniqueness for the equation with all tests. The field asks for the equation on divergence-free tests only. The step between them is the recovery of the pressure, also a textbook fact.
5. **`FreeEquation.chart_sup`.** This bound in the ring chart is not displayed as one formula. It follows from (6.1) and (6.4) with the norm identity (7.3) by substitution.

**Fields that no proof uses.** `Train.ψ_equation`, `Train.expansion_fixed`, `TrainPressure.momentum`, `TrainPressure.decay`, `FreeResponse.flat`, `RawLift.raw_bounded` and `RawLift.datum_ne_zero` are not used in the proofs. They only say which objects of BCL are meant.

**What is not assumed.** BCL prints (7.20) to (7.22) for $\varepsilon = e^{-d/\nu}$ with $d$ in a compact interval. The paper needs all $0 < \varepsilon \le \varepsilon_0$ at one viscosity. This is proved in `NoFeller/Flat/`. The continuity in the radius, the bounds (6) of the paper, the regularity, the datum and the heat remainder for each radius are proved in `NoFeller/RayExists/`, `NoFeller/RayCont/`, `NoFeller/RawCont/` and `NoFeller/RawSobolev/`.

**Brownian motion.** `exists_brownian` gives one real Brownian motion. Independent families, the filtration and the driving noise are constructed from it. The files `NoFeller/Wiener/RegularContent.lean` and `NoFeller/Wiener/KolmogorovExtension.lean` are taken, the second with changes, from [kolmogorov_extension4](https://github.com/RemyDegenne/kolmogorov_extension4), commit c20f168ed693537c78111ffeabc2ab5f384e35d6, Copyright (c) 2023 Rémy Degenne, authors Rémy Degenne and Peter Pfaffelhuber, Apache License 2.0. The other files of that folder are written for this library.

## Conventions

- `Dom.space` is $\mathbb{R}^3$. `Dom.torus` and `Dom.torusZero` are the torus $\mathbb{R}^3/\mathbb{Z}^3$ with unrestricted mean and with mean zero. A field on the torus is given by its values on the unit cube centered at 0.
- The noise is $\sum_k G(u)_k\, dW^k$ with independent real Brownian motions $W^k$ and a countable index set. This is cylindrical Brownian motion in an orthonormal basis of the noise space.
- `WeakSol` asks only that the tested noise terms are continuous local martingales with the covariance density $G(u)G(u)^\ast$. `MartSol` adds the Brownian motions and the Itô integrals. Suitable solutions are of the second kind. Stopped-energy and heat-subtracted solutions are of the first kind, so `stopped_dense` and `romito_dense` speak about at least as many solutions as the paper.
- The Itô integral of $f$ against $W$ is described by its properties: a continuous local martingale from zero whose bracket with each $W^k$ is $\int f_k\,dt$ and whose own bracket is $\int \sum_k f_k^2\,dt$. For a countable family of Brownian motions this determines it.
- In the energy inequality the pressure is the solution in $L^2$ of $-\Delta p = \sum_{i,j} \partial_i \partial_j (u_i u_j)$, with mean zero on the torus. It is asked for at almost every time.
- The law of a solution on $[0, T]$ is a measure on the functions from $[0, T]$ to $H$ with the sigma field of the time evaluations, as in the paper.
- The norm of $H^s$ contains the double integral over $|y| < 1$ with the factor $s$. For $s = 0$ it is the norm of $H$.
- "For each sufficiently small fixed $t$" is written `∃ T, 0 < T ∧ ∀ t, 0 < t → t < T → …`. The number $T$ may depend on the datum and on the diffusion, as in the paper.
- The two sequences in (ii) have independent late indices $n$ and $m$ in the separation.

## The statements about selections are not empty

`exists_selection` and `exists_selection_stopped` prove that selections of suitable solutions and of stopped-energy solutions exist, for every diffusion. The second follows from the first, because every suitable solution is a stopped-energy solution (`MartSol.IsSuitable.isStopped`). That solutions of Romito's class exist is not formalized. `romito_dense` holds for every solution and every selection of that class.

## Lean's default values

- An integral of a function that is not integrable is `0`, and a derivative that does not exist is `0`. The comments at the definitions say where this could matter.
- `mulOp` and `srcOf` are `0` outside their space. The library proves that the coefficients in use are bounded and that the inlet sources in use are in the space, for small viscosities. `wgrad` is `0` for a field without a weak gradient. It is used at almost every time, when the velocity is in $H^1$.
- `Ring.inverse` in `FlatInverse.curved` is `0` for an operator that is not invertible. `FlatInverse.curved_right_inverse` proves the identity $A_\varepsilon J_\varepsilon = 1$ that is needed: for every $d > 0$, every small loss exponent $m$ (depending on $d$), every small viscosity (depending on $d$ and $m$) and all $0 < \varepsilon \le e^{-d/\nu}$.

## Which parts of the theorems are not conditional

`suitable_exists`, `exists_profile_of_ray`, `prop_3_1`, `local_estimate`, `prop_6_1`, `romito_estimate`, `suitable_closure`, `Rom.isStopped` and `Selection.not_fellerAt` have no result of others as a hypothesis. `suitable_exists` and `suitable_closure` hold for every datum in $H$. The others speak about the objects of the previous step, for example about every ray of backgrounds or about every profile.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
