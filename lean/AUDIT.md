# Kernel axiom audit

Lean reported dependencies for 11 distinct declarations in 11 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LaughlinBerry.braiding` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.charge` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.circuit` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.flux_irreducible` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.flux_loops` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.pins_gap` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.protection` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.response` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinBerry.state_bundle` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinSurface.eventual_gap` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `LaughlinSurface.magnetic_gap` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
