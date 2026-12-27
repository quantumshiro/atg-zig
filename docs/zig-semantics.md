# Source-level Zig proofs

Lean checks the behavior of the functions below for **all inputs in their stated domains**. Each check has two parts. A fresh parse of the Zig declaration must match a typed program in Lean. A universal theorem about the execution of that same program must then hold.

For example, `layout.decode` visits the dimensions in reverse. If it encounters a zero dimension, it returns `InvalidDimension`. The suffix already written stays in the output. The theorem covers those writes, including when the original buffer contained uninitialized slots.

## Run the checks

Follow the [Lean setup](../verify/README.md), then run these commands in the repository root.

```sh
zig build verify
zig build verify-negative
zig build lean-cases
```

The last command prints the generated declarations. Search for `namespace ZigSourceCheck`. Each `ast_*` declaration records the parser output and each `checked_*` theorem checks an aligned program. The negative suite changes individual tokens and node kinds, and requires Lean to reject each changed equality on its expected line.

## Coverage

The theorem names in this table live in `AtgCheck.Zig`. The [core imports](../verify/AtgCheck/ZigCore.lean) collect their definitions.

| Source function | Theorem | Guarantee |
|---|---|---|
| [layout.size](../src/layout.zig) | `Size.correct` | Exact product, earliest zero dimension or overflowing prefix, including a zero after an overflow |
| layout.encode | `Encode.correct` | Row-major index with last site moving fastest. The index itself must fit. The full product may be larger. |
| layout.decode | `Decode.correct`, `Decode.before_zero`, `inverse` | Exact result, writes before failure, valid digits and both encoder/decoder round trips |
| layout.contains | `Contains.correct` | Exact slice membership |
| layout.checkSet | `CheckSet.correct` | Bounds and absence of duplicates, with the first offending index checked in source order |
| layout.permutation | `Permutation.correct` | Acceptance exactly for permutations of the complete index range |
| layout.mask | `Mask.correct` | Allocation outcome and the complete initialized membership array on success, with the same index checks as `checkSet` |
| layout.groupedShape | `Group.correct`, `Group.by_group` | Per-group products, empty groups of size one, product conservation and exact error conditions |
| [exterior.splitSign](../src/exterior.zig) | `Sign.correct`, `Sign.splice_correct` | Two one-bit accumulators compute the signed color-block expansion in [Appendix B](appendix-b.md) over every field |
| [algebra.gcd](../src/algebra.zig) | `Gcd.correct`, `Gcd.bound` | Euclidean gcd on all u256 inputs in at most 512 loop iterations |
| [combinatorics.binomial](../src/combinatorics.zig) | `Choose.correct` | Exact binomial coefficient or `Overflow`. Division has zero remainder and the wide product fits u128. |
| combinatorics.multinomial | `Multinomial.correct` | Exact factorial quotient and agreement with Mathlib's `List.multinomial`. Both the total length and the coefficient must fit. |
| combinatorics.subset | `Subset.correct` | Exact lexicographic unranking. Rejected indices and oversized counts leave the output buffer untouched. |
| combinatorics.subsetIndex | `SubsetIndex.correct`, `Combinations.source_order` | Exact rank, including the first-error rule for malformed inputs. Ranking and unranking realize opposite directions of the same order-preserving bijection. |
| combinatorics.nextSubset | `NextSubset.correct`, `NextSubset.successor` | On increasing in-range input, move to the immediate successor or preserve the final subset. The binomial coefficient can exceed a machine word. |
| [Rational.int, init, normalized](../src/algebra.zig) | `Scalar.Fraction.int_correct`, `init_correct`, `normalized_correct` | All i128 numerator and denominator pairs. Reports a zero divisor or unrepresentable reduced pair. The private i256 helper has a separate raw result covering its extreme values. |
| Rational.add, sub, mul, div | [Scalar.Fraction binary operations](../verify/AtgCheck/ZigRationalArithmetic.lean) | Exact arithmetic on every representable pair of canonical rationals, including denominator sign, division by zero and final cast overflow |
| Rational.neg, eql, order | [Scalar.Fraction comparisons and sign](../verify/AtgCheck/ZigRationalOrder.lean) | Exact negation with overflow, agreement of structural and rational equality, and exact comparison by cross-products |
| Rational.toDyadic | [Scalar.Fraction.toDyadic_correct](../verify/AtgCheck/ZigRationalToDyadic.lean), [Scalar.round_trips](../verify/AtgCheck/ZigScalarRoundTrips.lean) | Conversion succeeds exactly for power-of-two denominators. Both conversion round trips recover the original record when the destination can express its value. |
| Rational.roundBinary | [Scalar.Fraction.roundBinary_correct](../verify/AtgCheck/ZigRationalRound.lean), [transfer_correct](../verify/AtgCheck/ZigRoundTransfer.lean) | The closest grid point with ties to even at every u7 precision. The selected integer agrees with the real digit construction in §16. |
| Rational.multiple | [Scalar.Fraction.multiple_correct](../verify/AtgCheck/ZigRationalMultiple.lean) | Exact membership in the signed-power grid for every u32 radix and i64 exponent. Radices below two are rejected. |
| [Dyadic.init, pow2, normalize](../verify/AtgCheck/ZigDyadKernel.lean) | `Scalar.Dyad.init_correct`, `pow2_correct`, `normalize_correct` | All constructor inputs. Unique odd coefficient or canonical zero. The private normalizer has an additional result for every i256 and i64 pair. |
| Dyadic.add, sub, combine | [Scalar.Dyad addition](../verify/AtgCheck/ZigDyadCombine.lean) | Exact sum or difference, with overflow exactly when no canonical representation fits. Includes zero and the early gap test. |
| Dyadic.neg, eql | [Scalar.Dyad sign and equality](../verify/AtgCheck/ZigDyadBasic.lean) | Negation of every valid operand fits. Structural equality is equivalent to equality as rationals. |
| Dyadic.mul, div | `Scalar.Dyad.mul_correct`, [div_correct](../verify/AtgCheck/ZigDyadDivision.lean) | Exact product and quotient with distinct zero divisor, non-dyadic quotient and overflow errors |
| Dyadic.multiple, denominatorBits | [Scalar.Dyad grid membership](../verify/AtgCheck/ZigDyadMultiple.lean) | Membership in $2^e\mathbb{Z}$ for all i64 exponents and exact exponent of the reduced denominator |
| Dyadic.logAbsCeil, height | [Scalar.Dyad magnitude and height](../verify/AtgCheck/ZigDyadHeight.lean) | Least signed exponent bounding the nonzero magnitude, or null at zero. Height is the least nonnegative exponent bounding both magnitude and denominator. |
| Dyadic.toRational | [Scalar.Dyad.toRational_correct](../verify/AtgCheck/ZigDyadToRational.lean) | Reduced fraction whenever its two i128 fields fit, including $-2^{127}$ |
| [Ops.fromInt, eql, check, add, sub, neg, mul, conj](../verify/AtgCheck/ZigGenericDispatch.lean) | [Family.specializations](../verify/AtgCheck/ZigFamilies.lean) | Dispatch selects the exact signed or record method. Success respects the mathematical operation on the stored value. Equality is exact and conjugation is the identity for these types. |
| Ops.div | [Family.Ops.div_correct](../verify/AtgCheck/ZigGenericDivision.lean) | Rejects a zero divisor. Signed division checks the minimum integer divided by minus one before taking a remainder. Each exact specialization has a separate quotient theorem. |
| Ops.pow | [Family.Ops.pow_correct](../verify/AtgCheck/ZigGenericPower.lean) | Binary powering gives the mathematical power in any monoid with a valid representation and multiplicative law, or a declared arithmetic failure. |
| isPrime | [Family.Trial.isPrime_correct](../verify/AtgCheck/ZigTrialPrime.lean) | Agreement with `Nat.Prime` on every u32 input within 32,767 loop iterations |
| PrimeField.int, eql, add, sub, neg, mul | [Family.Residue](../verify/AtgCheck/ZigResidueArithmetic.lean) | Exact residues and equality on canonical representatives. Widening and reduction fit even at the upper limit of a u32 modulus. |
| PrimeField.div | [Family.Residue.div_correct](../verify/AtgCheck/ZigResidueDivision.lean) | Exact division in `ZMod` for prime modulus and nonzero divisor, including modulus two. Zero takes the error branch. |
| [Matrix.init, fromSlice, clone, identity](../verify/AtgCheck/ZigMatrixTheorems.lean) | `Dense.Mtx.matrix_init`, `matrix_from_slice`, `matrix_clone`, `matrix_identity` | A fresh, fully initialized matrix with the given dimensions, including zero rows or columns |
| Matrix.deinit | [Dense.Mtx.deinit_correct](../verify/AtgCheck/ZigMatrixRelease.lean) | Releases the owned block, invalidates existing windows into it and poisons the receiver |
| Matrix.row, get, set | [Dense.Mtx.row_correct](../verify/AtgCheck/ZigMatrixRow.lean), [matrix_get and matrix_set](../verify/AtgCheck/ZigMatrixStorage.lean) | Row windows retain the original allocation. Reads give the selected entry. A write updates that entry and preserves all others. |
| Matrix.eql, transpose, submatrix, swapRows | [Dense.Mtx reindexing](../verify/AtgCheck/ZigMatrixReindex.lean) | Exact equality and agreement with transpose, arbitrary ordered row and column selections, and the row transposition of two indices |
| Matrix.add, mul, kronecker | [Dense.Mtx products](../verify/AtgCheck/ZigMatrixProducts.lean) | Agreement with Mathlib matrix addition, multiplication and Kronecker product. Success preserves both inputs. A failed arithmetic operation frees the output. |
| [Tensor.init, fromSlice, clone, deinit](../verify/AtgCheck/ZigTensorInit.lean) | [Dense.Ten storage](../verify/AtgCheck/ZigTensorStorage.lean), [deinit_correct](../verify/AtgCheck/ZigTensorRelease.lean) | Independent shape and data blocks, ordered error checks, cleanup of both blocks and invalidation of the receiver |
| Tensor.get, set | [Dense.Ten access](../verify/AtgCheck/ZigTensorAccess.lean) | Every coordinate tuple, including length mismatches and out-of-range indices. With a valid shape these checks never overflow. |
| Tensor.sameShape, eql | [Dense.Ten equality](../verify/AtgCheck/ZigTensorEquality.lean) | Shape rejection precedes entry reads. Tensors on the same format compare as functions on all coordinates. |
| Tensor.supportSize | [Dense.Ten.supportSize_correct](../verify/AtgCheck/ZigTensorSupport.lean) | Cardinality of the nonzero support. The counter fits at every iteration. |
| Tensor.scale, add, sub, combine | [Dense.Ten arithmetic](../verify/AtgCheck/ZigTensorArithmetic.lean) | Pointwise right multiplication, addition and subtraction. The unselected branch cannot raise an error. |
| Tensor.product | [Dense.Ten.product_correct](../verify/AtgCheck/ZigTensorProduct.lean), [all_products](../verify/AtgCheck/ZigTensorPairedTable.lean) | Each leg pairs a left and a right coordinate. Covers the reverse digit loop, all four scalar families, shape errors, allocation and cleanup. |
| Tensor.inner | [Dense.Ten.inner_correct](../verify/AtgCheck/ZigTensorInner.lean) | Sum of the entrywise products after applying conjugation to each left argument, or a declared arithmetic failure |

## Reading a theorem

These examples use the executable [typed programs](../verify/AtgCheck/ZigKernels.lean). The first two reduce to closed results. The third holds for arbitrary inputs.

```lean
import AtgCheck.ZigCore

open AtgCheck.Zig

example :
    (Kernels.encode.run 64 0 {} ([2, 3], [1, 2], ())).2 = .ok 5 := by
  rfl

example :
    Kernels.decode.run 64 2 {} ([0, 3], 5, [none, none], ()) =
      (([0, 3], 5, [none, some 2], ()), .error (.err .invalidDimension)) := by
  rfl

example (n k : ℕ) (hn : Fits 64 n) :
    (Kernels.binomial.run 64 0 {} (n, k, ())).2 =
      checkedWord 64 (n.choose k) := by
  exact congrArg Prod.snd (Choose.execute (by decide) (by decide) hn 0 {} k)
```

The first two numeric arguments to `run` are the bit width of `usize` and the loop budget. The next argument supplies named local calls. The tuple contains the arguments in declaration order and ends in `()`. The result contains the final argument store and a success or failure. A failed call can leave observable writes.

- The width is positive. The binomial and multinomial proofs use widths at most 64. The model represents unsigned values by naturals. `Fits p x` means `x < 2^p`. Several theorems extend to larger natural inputs than the source type admits.
- Slice and range iteration are structurally finite. Only `while` consumes a budget. For `decode` the length of the dimensions suffices. For `gcd` the proof bounds the required iterations by twice the operand width. For `subset` the ambient size `n` suffices. For `nextSubset` the length of the subset suffices. These bounds hold for every larger budget too.
- A caller provides live slices with representable lengths and values. The immutable inputs and writable output use disjoint storage. A writable slot can start uninitialized. The layout routines model allocation by an explicit success bit for the one fresh buffer. The model drops the private array on failure and returns its contents on success.
- Linked calls use the callee's own evaluator. For example, `CheckSet.link` connects `permutation` to `checkSet` and `contains`, and `Choose.link` connects `multinomial` to `binomial`. Other imports do not affect these theorems.

## Exact fractions

The [scalar interpreter](../verify/AtgCheck/ZigScalarEval.lean) uses the same signed machine checks and typed argument slots. Its immutable methods expose the returned value or error. The generator checks the record fields, named constants and error set in addition to each method. The runtime links connect the private normalization call to its actual source program and the Euclidean gcd loop.

`Scalar.Fraction.pair q` stores Lean's reduced numerator and positive denominator. `Representable q` states that both fit i128. Public binary methods take any two such values. The proofs allow intermediate denominators larger than i128 and prove that the widened i256 operations used by these methods are safe. The output must fit after reduction. For instance, negating a reduced numerator of `minInt(i128)` returns `Overflow`. Division by zero has its own error even though Lean's rational division is total.

The [private normalizer](../verify/AtgCheck/ZigNormalizeRaw.lean) additionally accepts arbitrary i256 pairs. Its raw formula retains all casts and division checks. In particular, a gcd of `2^255` cannot be cast to i256. The [public refinement](../verify/AtgCheck/ZigNormalize.lean) excludes this case by proving strict magnitude bounds at the caller.

For a radix $D \ge 2$, `multiple(q,D,e)` checks whether $q = nD^e$ for some integer $n$. With negative $e$, the divisor loop cancels $\gcd(d,D)$ from the denominator $d$ at each step. This handles composite radices. Each successful division at least halves the nonzero operand, so at most 128 iterations suffice even when $e$ is the smallest i64. The evaluator's budget of 512 also covers each nested gcd.

The [nearest-even theorem](../verify/AtgCheck/ZigRationalNearestSpec.lean) bounds the rounding error by $2^{-b}/2$ for $b$ bits. For example, at zero bits both $-3/2$ and $-5/2$ choose $-2$. The [§16 bridge](../verify/AtgCheck/ZigRoundTransfer.lean) proves that the selected integer is exactly `Transfer.Radix.nearest` applied to the same input scaled by $2^b$ in the reals. The checked result can still overflow if the rounded grid point needs a wider coefficient.

## Exact dyadics

A pair $(m,e)$ denotes $m\,2^e$. The [normal form](../verify/AtgCheck/ZigDyad.lean) requires an odd coefficient or the pair $(0,0)$. A valid pair also fits i128 and i32. The theorem `Scalar.Dyad.unique` compares unbounded normal forms. It lets the proofs conclude that a failed field check rules out every valid representation of the mathematical value.

Three boundary cases illustrate the guarantees.

- [Normalization](../verify/AtgCheck/ZigDyadNormalize.lean) can accept an even coefficient as small as `minInt(i128)`. Removing the trailing zero bits gives $-1$ and increases the exponent by 127. An exponent above `maxInt(i32)` after normalization causes `Overflow`.
- For the [gap test](../verify/AtgCheck/ZigDyadGap.lean), suppose both coefficients are nonzero and the exponents differ by at least 128. In units of the smaller power, the larger term has magnitude at least $2^{128}$. The smaller term is odd and has magnitude strictly below $2^{127}$. Their sum or difference remains odd and too large to fit, even with cancellation.
- [Exact division](../verify/AtgCheck/ZigDyadProduct.lean) distinguishes $1/3$ from a power of two beyond the exponent range. The first has no finite dyadic expansion. The second returns `Overflow`. A zero divisor returns `DivisionByZero` before checking divisibility.

The [height theorem](../verify/AtgCheck/ZigDyadBound.lean) says that `heightValue x ≤ j` holds exactly when the reduced denominator and absolute value of $x$ are both at most $2^j$. This holds for every natural $j$, including zero. All 15 exact methods have source proofs. The floating-point conversion is outside this fragment.

## Generic exact arithmetic

[Family.Specializations](../verify/AtgCheck/ZigFamilies.lean) connects the source methods of `Ops(K)` to four interpretations. The [interface](../verify/AtgCheck/ZigExactOps.lean) relates the stored Zig value to its mathematical value. Each successful operation must preserve that relation. A failed operation must report an allowed error. Neither a safety trap nor a timeout is allowed. A zero divisor has its own exact rule.

| Type passed to `Ops` | Mathematical values | Possible arithmetic failures away from zero divisors |
|---|---|---|
| [Signed integer](../verify/AtgCheck/ZigSignedOps.lean) of width at least two | Integers embedded into any characteristic-zero field | Overflow or non-exact division |
| [Rational](../verify/AtgCheck/ZigFractionOps.lean) | Reduced rational numbers | Overflow |
| [Dyadic](../verify/AtgCheck/ZigDyadicOps.lean) | Dyadic rationals | Overflow or non-exact division |
| [PrimeField](../verify/AtgCheck/ZigResidueOps.lean) | `ZMod m` with prime `m` | None |

The [factory checks](../verify/AtgCheck/ZigGenericKernel.lean) cover the compile-time parameters, aliases, declarations preceding the returned struct, its constants and fields, and all matched methods. The interpreter retains the branches for floating-point and complex arithmetic as closed syntax. Those branches would trap if evaluated. The proofs exclude them for each exact specialization. `Ops.abs`, real and complex arithmetic, and conversions to floating point remain outside the claim.

For `Ops.pow`, the `usize` bit width suffices as the iteration budget. The rational methods additionally need 512 iterations for their gcd calls. The prime-field proof requires a word width of at least 32. [Residue.accepted_iff](../verify/AtgCheck/ZigResidueOps.lean) connects the trial loop to the field laws, using 32,767 iterations for the compile-time predicate. The source trace checks the requested compiler branch quota. The theorem counts loop iterations in the interpreter and makes no claim about Zig's internal quota accounting.

## Dense matrices

[Dense.Mtx.specializations](../verify/AtgCheck/ZigMatrices.lean) applies the four exact arithmetic proofs to the [matrix methods](../verify/AtgCheck/ZigMatrixTheorems.lean). The mathematical representation of an $m$ by $n$ array is a Mathlib `Matrix (Fin m) (Fin n) R`. For the Kronecker product the second matrix's index moves fastest in both axes. [The reindexing proof](../verify/AtgCheck/ZigMatrixFinite.lean) identifies those two indices with `finProdFinEquiv`.

[Heap](../verify/AtgCheck/ZigDenseHeap.lean) assigns a logical identifier to each allocation. A slice records its identifier, offset and length. Access checks the allocation's lifetime, element type and bounds. Uninitialized slots are explicit. An arbitrary allocation policy can refuse storage, and a zero-length request always succeeds. Deallocation checks the owner and requires a complete allocation. The [frame rules](../verify/AtgCheck/ZigDenseOutcome.lean) distinguish leaving every existing block intact, returning a fresh allocation, and releasing all temporaries on error. The [interpreter](../verify/AtgCheck/ZigDenseEval.lean) executes the loops with the source's pointer captures, early returns and deferred cleanup.

For example, `mul` accumulates into a zero-initialized row. Whenever the left entry is zero the program skips an entire row of the right matrix. [The loop proof](../verify/AtgCheck/ZigMatrixMultiply.lean) accounts for that branch and checks that the partial dot products still agree. Overflow may interrupt a bounded scalar calculation even if the final mathematical value would fit. Over a prime field, [Computes.total](../verify/AtgCheck/ZigMatrixFinite.lean) gives a result whenever the dimensions agree, the output size fits and the allocator grants storage.

The factory trace includes the declarations of nested result types. Its equality alone makes no execution claim about their nested methods or Gaussian elimination.

## Dense tensors

The dimensions $d_0,\ldots,d_{n-1}$ describe a function on $\prod_i \mathrm{Fin}(d_i)$. [Coord.sites](../verify/AtgCheck/ZigTensorLayout.lean) builds an OpenAI [Layout](../verify/vendor/openai/OAI/NumberTheory/Transcendence/Tensor/Layout.lean) with one site per leg. [Coord.order](../verify/AtgCheck/ZigTensorIndex.lean) gives the equivalence with linear indices, and both directions respect the site's equality relation. The equivalence and source decoder agree on every stored position. The empty list gives the scalar format with one slot.

[Dense.Ten.specializations](../verify/AtgCheck/ZigTensors.lean) applies the exact arithmetic theorems to finite tensor operations. [InnerLaw](../verify/AtgCheck/ZigTensorInnerLoop.lean) also allows a general represented conjugation. The four exact scalar implementations use the identity. Floating-point and complex arithmetic still require their own laws.

Each constructor duplicates the shape before allocating data. If the second allocation fails, the private shape copy is freed. [Code.frame](../verify/AtgCheck/ZigDenseLocals.lean) checks whether execution preserves a variable before [moving its release](../verify/AtgCheck/ZigDenseDeferred.lean) past the body of a scope. The [ownership theorem](../verify/AtgCheck/ZigTensorOwnership.lean) allows arbitrary internal temporaries. A successful tensor creation leaves only its two fresh blocks live, and an error restores all caller-owned storage.

## Element pointers and lowering

The [pointer fragment](../verify/AtgCheck/ZigPointerSource.lean) covers the synchronized loops in `subset` and `nextSubset`. Its direct interpreter stores through a captured element address. The lowered program stores through the loop index. [Pointer.eliminate](../verify/AtgCheck/ZigCapture.lean) proves both executions agree using a [frame rule](../verify/AtgCheck/ZigFrame.lean) that preserves the index across the inner search loop. [Pointer.modify_eq](../verify/AtgCheck/ZigPointerUpdate.lean) justifies lowering a compound slot assignment when evaluating the index has no write effects.

The order proof also explains a boundary case in `nextSubset`. For `n = maxInt(usize)` and the subset `[0, 1, n-3, n-1]`, the pivot becomes `n-2`. The next entry fits, but adding its position `3` to the pivot would overflow. The source first computes the distance `j-i`. [Combinations.fill_step](../verify/AtgCheck/ZigNextSlot.lean) proves that every intermediate result fits for all valid inputs.

## Trust and scope

1. [Build inputs](../src/zig_sources.zig) embed the actual source files. The [extractor](../tools/zig_ast.zig) uses Zig 0.16's `std.zig.Ast`, looks up the declarations and writes their lexemes with nested node tags. It rejects parse errors and ambiguous declarations. The trace preserves punctuation, grouping, operators and names. Whitespace and ordinary comments do not affect it.
2. Lean defines [values and safety checks](../verify/AtgCheck/ZigMachine.lean), [expressions](../verify/AtgCheck/ZigExpression.lean), [control flow](../verify/AtgCheck/ZigControl.lean) and [commands](../verify/AtgCheck/ZigCommand.lean). It distinguishes declared errors, safety traps and an exhausted budget. A typed variable reference selects its slot in the lexical stack.
3. [Syntax projection](../verify/AtgCheck/ZigSource.lean) recovers token traces from those programs. [Type checks](../verify/AtgCheck/ZigTyping.lean) and [alignment checks](../verify/AtgCheck/ZigAlignment.lean) constrain implicit promotions, inferred declarations, name resolution, writable variables, loop context and error propagation.
4. The [generator](../tools/zig_cases.zig) supplies the actual parser output and asks Lean to prove the syntax and alignment equations by `rfl`. It checks the source aliases for `std` and `math`. The proof of the behavioral claim refers to the very same program. Each checked theorem has an axiom report.

This verifies the selected functions under the stated **source semantics**. The trusted boundary includes the Zig parser and extraction of the declaration traces, the interpretation of the supported Zig constructs and standard-library primitives, and the Lean kernel. The subset models checked arithmetic, integer division and casts, membership, initialization and successful or failed allocation. It abstracts addresses, allocator internals and actual byte-level memory effects. The checks do not establish the correctness of Zig's compiler, machine code, unsafe aliases, or unlisted functions.
