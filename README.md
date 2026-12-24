# rm-bsd

Lean 4 formalization and computation scripts for the paper *The Birch–Swinnerton-Dyer Formula from the Places Principle of Relational Mathematics*.

## What the check establishes, and what it does not

Lean checks that the BSD statement follows from named hypotheses. For an elliptic curve `E : WeierstrassCurve ℚ`, `RMBSD.bsd` proves that, from the hypothesis structures `Modularity`, `Archimedean`, `FinitePlaceTheorems` and `PlacesClose`, the Tate–Shafarevich group is finite, the analytic order of vanishing at `s = 1` equals the rank, and the leading coefficient satisfies the exact formula. The curve, its group of rational points, its rank, its L-series and the analytic order are Mathlib objects. Lean does not check the cited theorems (modularity, Kato, the control theorem, Kim, and the other classical inputs), which enter as named hypotheses, and it does not check the places principle, which enters as `PlacesClose`; their meaning and derivation are argued in the paper. No declaration in these files uses `Classical` directly; `Classical.choice` enters only through Mathlib (real and extended real numbers, cardinalities, analytic functions), as `#print axioms` shows.

## Files

| File | Contents |
|---|---|
| `RM_Logic.lean` | Excluded middle and natural-number description as named principles. Lean core only. |
| `RM_BSD.lean` | The chain: k-leg spaces, the law at the real place, membership at the finite places, finiteness of Sha, rank equals order, the exact formula. Main theorems `RMBSD.bsd` and `RMBSD.bsd_rank_LSeries`. |
| `RM_BSD_Audit.lean` | `#print axioms` for the main theorems and a scan of all `RMBSD.*` and `RMLogic.*` declarations for direct uses of `Classical`. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build setup: Lean 4.34.1, Mathlib v4.34.1. |
| `scripts/double-zeros/` | Corollary (double zeros of rank two): `scale_test.py` and its saved output for N = 10^7. |
| `scripts/computed-support/` | Remark (computed support): Kurihara numbers, tame-place law tests, p-adic L-series and p-adic BSD ratios, the scan of curves of orders 2 and 3, with saved outputs. |

## Build

1. Install `elan`: `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`
2. In this folder:

```
lake exe cache get   # downloads the Mathlib build cache
lake build           # builds RM_Logic, RM_BSD, RM_BSD_Audit
```

The audit messages (axioms and the scan count) are printed while `RM_BSD_Audit.lean` is built.

## Rerunning the scripts

The scripts use Python 3 with `numpy`, and `cypari2` (PARI/GP) for the computed-support scripts.

Double zeros (Corollary): counts, for squarefree n ≤ N with n ≡ 1, 2, 3 mod 8, Tunnell's value a(n) against the Monsky 2-Selmer rank s(n).

```
python3 scripts/double-zeros/scale_test.py 10000000
```

The rows `('zero', s)` count n with L(E_n, 1) = 0 by Monsky rank s; the output should match `scale_test_1e7.txt` (191,944 of 213,318 with s = 2).

Computed support (Remark): run from inside the script's folder, since some scripts read files next to them. Examples:

```
cd scripts/computed-support/gen
python3 arch.py                                  # real-place constants for 389a1 and 5077a1
python3 genlaw.py "[0,1,1,-2,0]" 200 400 389a    # tame-place law test for 389a1
cd ../rmB
python3 lp.py "[0,0,1,-7,6]" 7 4                 # p-adic L-series of 5077a1 at p = 7
python3 nummsym.py "[1,-1,0,-79,289]" 5 5        # order 4: 234446a1 at p = 5
python3 nummsym.py "[1,-1,0,-79,289]" 7 4        # order 4: 234446a1 at p = 7
```

Each script states its arguments in its first lines. The `.txt` and `.pkl` files are saved outputs.

## Paper

T. Eyo, *The Birch–Swinnerton-Dyer Formula from the Places Principle of Relational Mathematics*, preprint, Zenodo, 2026, doi:10.5281/zenodo.TBD-BSD.

## How to cite

T. Eyo, *rm-bsd: Lean 4 formalization for the Birch–Swinnerton-Dyer conjecture in Relational Mathematics*, 2026, doi:10.5281/zenodo.TBD-CODE-BSD.

## Licence

Copyright 2026 Timothy Eyo. Licensed under the Apache License, Version 2.0. See `LICENSE`.
