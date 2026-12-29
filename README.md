> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-22-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 22 (`google-deepmind/formal-conjectures#12778`: can `N^2` have only decimal digits `0` and `1`, other than `N = 10^k`?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow22`)

All 8 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero imports, zero `sorry`, zero `native_decide`, zero `set_option`):

- `pow_ten_sq_binary`: for all `k : Nat`, `(10^k)^2` has only decimal digits `0` and `1`.
- `mul_ten_sq_iff`: for all `N : Nat`, `AllBinaryDigits ((10 * N)^2) <-> AllBinaryDigits (N^2)`.
- `last_digit_one_or_nine`: if `10 nmid N` and `AllBinaryDigits (N^2)`, then `N % 10 = 1 \/ N % 10 = 9`.
- `sq_mod_100_eq_one`: if `10 nmid N` and `AllBinaryDigits (N^2)`, then `N^2 % 100 = 1`.
- `sq_mod_1000_eq_one`: if `10 nmid N` and `AllBinaryDigits (N^2)`, then `N^2 % 1000 = 1` (since `011, 101, 111 === 3, 5, 7 mod 8` cannot end an odd square).
- `mod_250_pm_one`: if `10 nmid N` and `AllBinaryDigits (N^2)`, then `N % 250 = 1 \/ N % 250 = 249`.
- `sumDigits_sq_mod_three_ne_two`: for all `N : Nat`, `sumDigits (N^2) % 3 != 2`.
- `mo22_le_1000`: for every `1 <= N <= 1000`, `AllBinaryDigits (N^2) -> exists k : Nat, N = 10^k`.

Note: `MO22.lean` includes trailing `#print axioms` statements at lines 401-408 so running `lean` prints axiom usage directly.

## Contents

- `MO22.lean` (`410` lines, `17,422` bytes, SHA256 `ba187328d8368524bf003b70086c1d80a8408a77fbc63857dec5d3e1e6a5849d`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO22.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjecture for all `N > 0` remains open.
