# Dyadic comparison and short tests

Definition 5.1 compares a target X with a supply Y on the same sites. At power n, add at most $2^{\varepsilon n}$ local restrictions of $Y^{\otimes n}$. Call the result P. Each entry must satisfy

$$X^{\otimes n} - P = G+L, \qquad G\in 2^{cn}\mathbb Z, \qquad |L|\le 2^{-cn}.$$

The denominator and magnitude of every local map entry are at most $2^{Hn}$. The constant H can depend on the two inputs and the accuracy and copy rates. The comparison requires a suitable construction at **all sufficiently large powers** for every positive accuracy rate c and every positive copy rate ε.

## Check a finite power

Use [modular.Witness](../src/modular.zig) with one list of local matrices per direct copy. Rows index target coordinates, columns index supply coordinates. Set `copy_bits` to the integer copy exponent and `height` to the allowed height at this power.

- `check` computes the residual modulo the upper lattice with bounded dyadics.
- `checkWide` returns two independent error tensors with [multiprecision coefficients](wide.md). It also reports the maximum map height and planned operation count. Call `deinit()` on its result.
- [comparison.Expansion.init](../src/comparison.zig) expands every supplied map into signed binary planes. Each row of the resulting matrix is a restriction of the supply. The expansion keeps the coefficients separate. Its term cap bounds the number of expanded rows.

## What a short test checks

For integral rows $w_i$ and an integral target g, a test at h bits asks whether every integral f with $|f_j|\le 2^h$ and $f\cdot w_i=0$ for all i also satisfies $f\cdot g=0$.

Let $2^p$ bound the number of entries, $2^q$ the magnitude of every row entry and $2^r$ the magnitude of every target entry.

| What you have | What follows | Zig |
|---|---|---|
| A two-error combination at precision $k\ge 2(p+h)+r+1$ | The short test at h bits passes | `Family.check`, `Bounds.guaranteed` |
| A test at $d+k$ bits with $d=3p+q+1+k$ | A combination exists at precision k with dyadic height at most d | `Bounds.transfer` |
| A proposed integer vector f | It refutes the supplied family exactly when it is short, kills all rows and pairs nontrivially with g | `Family.obstruction` |

The bounds are sufficient. For example, the Zig generator expands a map with entry $1+2^{-17}$ on the supply $(1,257)$. The target is $(1,1)$. At precision 8 the second residual has both a high part of −256 and a low part of $-257/2^{17}$. Lean proves that every test vector bounded by 4 passes. It also checks the counterexample $(257,-1)$ at 9 bits. That counterexample rules out the test for this particular family.

## Formal comparison

[Comparison.lean](../verify/AtgCheck/Comparison.lean) proves both estimates, identifies the short-test clause over the rationals with OpenAI’s `Tests` and proves `uniform_iff` for families with exponential dimension and linear bit bounds. The transfer uses OpenAI’s lattice lemmas. It is an existence proof.

[PaperMaps.lean](../verify/AtgCheck/PaperMaps.lean) defines the local maps, height, power witnesses and quantifiers above. [Palette.lean](../verify/AtgCheck/Palette.lean) shows how to replace a word over a finite alphabet with a polynomial number of signed local restrictions. [OrderToPaper.lean](../verify/AtgCheck/OrderToPaper.lean) proves that OpenAI’s singleton `AsymptoticOrder` implies the comparison in Definition 5.1 for a dyadic supply. The proof also permits arbitrary rational targets.

The reverse implication for unrestricted power-dependent local maps remains open here. The finite-family equivalence alone does not provide the fixed finite alphabet, grouping or spectator conditions in OpenAI’s comparison.

[Documentation](README.md) · [Run Lean](../verify/README.md)
