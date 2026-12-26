# Finite compression with errors

Run `zig build demo` to exercise [checkedCompression](../examples/demo.zig). The example rewires a circuit, compresses a sum and executes a controller. Inputs are finite binary trivalent programs with dyadic coefficients, meaning integers multiplied by powers of two.

## Read the demo output

A rail is a pair of binary endpoint indices. In this one-rail example, I is the two-by-two identity and J is the matrix of ones. The original circuit adds two internal wires that contribute a factor of one to I. The input sum is R = I + J + 2¹⁰⁰⁰I + 2⁻¹⁰⁰¹J.

| Quantity | Result |
|---|---|
| Retained sum F | I |
| Correction C | J, a single product with price bound zero |
| High error G | 2¹⁰⁰⁰I |
| Low error L | 2⁻¹⁰⁰¹J |
| External wires | Two before rewiring, zero after |
| Controller | Copies 46 words and evaluates the identity and F branches, giving Z = 2I |

The reduction from four terms to one counts retained terms. It does not measure elapsed time including search, certification and controller execution. R is the input sum. The example makes no assumption that an accelerator exists for Z in Section 15.

## Choose an entry point

- [certified.search](../src/certified.zig) tests every subset if the trial limit permits. Otherwise, it tries deleting one term at a time in input order. Size counts bits, gates, incidences and one additional unit per term. The correction has a separate budget. If nothing improves, all terms remain. Release the result of `Certificate.evaluate` with `freeValues`.
- `certified.shorten` tries deleting gates and eliminating internal indices in a single circuit. Each trial compares the cumulative error with the original circuit. Recheck it with `Replacement.verify`.
- `certified.compare` certifies that the difference between two term lists approximates zero. Pass both lists to `verifyDifference`. All `kept` flags refer to the difference and are false. Evaluating this certificate returns zero. Execute the second list to obtain the proposed replacement.
- [controller.run](../src/controller.zig) applies [rewire.generate](../src/rewire.zig) to each term, incorporates the local elimination exponents, then compresses the sum. Supply exactly 2E output pins for E rails. `Report.verify` replays wiring changes and checks the shortened sum, the certificate and Z = I + F. Release owned objects with `deinit`.

## Arithmetic and error budgets

[wide.Sum](../src/wide.zig) stores signed binary digits at distinct exponents. The highest digit determines the sign and the lowest determines the 2-adic valuation. Addition, subtraction and comparison avoid constructing huge denominators. Memory limits the digit count. Exponents use `i64`. The finite search uses [multiprecision contractions](wide.md) for every integer table, including intermediate gates with large path counts.

`Budget.theorem(E,k,B,V)` sets precision z = 1000E, denominator exponent limit B and correction price limit V < 2E. Place nonrail pins first, then alternate the left and right endpoints of each rail. The search sums all discarded terms before splitting them.

1. Subtract the nearest multiple G of $2^z$.
2. If the remaining magnitude is at most $2^{-z}$, take C = 0 and use the remainder as L.
3. Otherwise round the remainder to the nearest point C on the $2^{-B}$ grid. Keep the difference as L and require $|L| \le 2^{-z}$.

The centered choice handles cancellation across the grid boundary. Other rectangle decompositions or choices at a rounding tie can still change the price.

For each fixed nonrail assignment, the algorithm merges adjacent regions of C with equal coefficients. A mask and a value describe each rectangle as a product of per-pin indicators. For r ≥ 1 rectangles, distribute a common label to 2k terminals along a star with edge lengths at most two. This gives the price bound 2(2k−1)⌈log₂ r⌉. The zero correction has bound zero. Callers supply B and V for a finite instance. The code does not estimate the paper’s asymptotic constants.

## Rewiring and self-reference

`rewire.Options` supplies a corner label per gate and a finite sample of distance tables. The search checks separation from the cube and tries exchanging pairs of internal wires. Each exchange must reduce total distance by at least the specified gap on every sample, reduce the number of wires between distinct labels and preserve every output. Reusing the gap as a search threshold is an implementation choice.

The router recursively splits tagged permutations by the high address bit, checks tags at every level and uses two-input switches at the leaves. Defaults allow 16 rounds, 128 trials per round and 10 output pins. Distance comparisons use `f64`.

The controller receives its own fixed instructions as input to a random-access machine (RAM). It copies them to the initialization region, checks the selector range and reads a descriptor number indirectly from the advice table. The verifier checks the copy destination, instruction equality, memory trace and output. Equal terms retain separate selectors. Zig performs the contractions.

## Check a proposed accelerated output

`controller.checkFrame` accepts a separate proposal Ẑ and checks three conditions.

1. The correction and precision 100E for Z−Ẑ.
2. Divisibility at 20E and small-error precision 19E for F−Ẑ.
3. Divisibility at 20E and small-error precision 18E for the recovered identity.

In the tests, choosing Ẑ = F puts the entire identity into C and exceeds its budget. Choosing Ẑ = Z violates the second comparison.

## Remaining limits

Finite samples cannot establish uniform exclusion over all spectral spaces. The general construction in Sections 10–14, its shrinkage bounds and shared single-instruction, multiple-data (SIMD) hardware for all terms remain open here. Full self-application in Section 15 would also require the universal circuit with workers and messages. See the [Lean verification guide](../verify/README.md) for proof coverage and export limits.

[Documentation](README.md) · [Project overview](../README.md)
