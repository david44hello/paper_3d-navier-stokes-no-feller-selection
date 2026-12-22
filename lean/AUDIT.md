# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NoFeller.FlatInverse.curved_right_inverse` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.MartSol.IsSuitable.isStopped` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.Rom.isStopped` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.Selection.not_fellerAt` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.exists_brownian` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.exists_profile_of_ray` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.exists_ray` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.exists_selection` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.exists_selection_stopped` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.local_estimate` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.prevalent_no_feller` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.prop_3_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.prop_6_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.romito_dense` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.romito_estimate` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.stopped_dense` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.suitable_closure` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NoFeller.suitable_exists` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
