# Unconditional Characteristic-3 and Characteristic-9 Chowla and Goldbach Cancellation

Lean 4.36 formalization and standalone pure-Python verification suite for **unconditional power-saving bounds** on quadratic Legendre–Möbius (`\mu`) correlations, short cube-ball binary Goldbach, skewed multi-point correlations, and the zero-sign `\mathbb{F}_9` lift over `\mathbb{F}_3[T]` and `\mathbb{F}_9[T]` (**0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 `Real.log`**).

## Headline Results

- **Unconditional Full-Space Power Saving (`Theorem 5.1`):**
  ```
  |\sum_{F \in M_n(F_3[T])} \mu(F)| <= 3^{(1 - 1/144 + \varepsilon)n}
  ```
  across **all** `n mod 3`, via the characteristic-3 Frobenius-cyclic trinity (`T, T+1` vs `T^2+1` cubic vs quadratic reciprocity), universal zero-geometry Bézout–Hasse–Schmidt Stepanov–Weil, and exact `r = 6` Burgess optimization (`1/144`).
- **Unconditional Cube-Ball Binary Goldbach (`Theorem 5.2`):** Short cube-ball binary Goldbach correlation cancellation for `L > 7n/8` and twin Goldbach bijection at `r = 6`.
- **Unconditional Skewed Multi-Point Ladder (`Theorem 5.3`):** Density ladder `(1, 5/7, 37/63, 11/21, 17/35, 29/63)` at `r = 6` and `T^1`-only `3m+1` reduction.
- **Unconditional `\mathbb{F}_9 = \mathrm{GaloisField}\ 3\ 2` Zero-Sign Lift (`Theorem 5.4`):** Since `-1` is a square in `\mathbb{F}_9`, even-degree quadratic reciprocity collapses the sign twist (`9^{-1/144} = 3^{-1/72}` unconditional cancellation across all `n mod 3`).

## Repository Layout

```text
fq-char3-chowla-legendre/
├── LICENSE
├── README.md
├── lean/
│   ├── Char3Chowla.lean                                     # Root library import
│   ├── lakefile.toml
│   ├── lean-toolchain                                       # leanprover/lean4:v4.36.0
│   ├── verify_axioms.py                                     # Full DAG & #print axioms auditor
│   └── Char3Chowla/
│       ├── Part1F3PolyAndTrinityCRT.lean                    # 1,291 lines (F_3[T] & trinity CRT)
│       ├── Part2StepanovHasse.lean                          # 1,327 lines (explicit Stepanov–Hasse)
│       ├── Part3AllMod3AndLagrangeBurgess.lean              # 1,292 lines (all mod 3 & r=6 Burgess 1/144)
│       ├── Part4UniversalBezoutStepanovWeil.lean            # 1,332 lines (zero-geometry Bezout–Weil)
│       └── Part5UnconditionalChar3ChowlaAndGoldbach.lean    # 1,344 lines (unconditional Theorems 5.1–5.4)
└── python/
    └── wave117b_char3_repoD_master_audit.py                 # Standalone stdlib audit (9,106 assertions, 0 mismatches)
```

## Standalone Reproduction

```bash
# 1. Pure-stdlib mathematical & exhaustiveness audit (Python 3.10+, < 5 s, EXIT=0, 9,106 assertions)
python -B -I python/wave117b_char3_repoD_master_audit.py

# 2. Lean 4.36.0 build and full axiom audit (597 public theorems/lemmas strictly on {propext, Classical.choice, Quot.sound})
cd lean
python -B -I verify_axioms.py --project <path-to-prebuilt-mathlib-lake-project>
```

## Author

- **Author:** nap

## License

MIT License. See `LICENSE`.
