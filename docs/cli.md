# Calculate from JSON

Run these commands from the checkout with Zig 0.16.0. The CLI uses the public Zig library and needs no Lean installation.

| Command | What to look for |
|---|---|
| `zig build cli -- price examples/json/triangle.json` | Weight 1.5 and cut rank 2 |
| `zig build cli -- compress examples/json/wire.json` | Verified output, with the contraction bound reduced from 28 to 4 |
| `zig build cli -- digit examples/json/digit.json` | Value 1 from a worker that checks its intermediate bits |
| `zig build cli -- eval examples/json/parity.json` | Four settings, value 1 and zero errors |
| `zig build cli -- plan examples/json/self.json` | 16 pins, two receipts and 12 assignments |
| `zig build cli -- self examples/json/self.json` | Successful identity check on the controller's own image |

Build once for scripts and run the executable directly. Each success writes one JSON object to stdout. An error writes a diagnostic to stderr and returns a nonzero exit code. A dash reads stdin. The input limit is 2 MiB.

~~~sh
zig build install-cli -Doptimize=ReleaseSafe
zig-out/bin/atg --help
zig-out/bin/atg price - < examples/json/triangle.json
~~~

## Price a shared index

[triangle.json](../examples/json/triangle.json) places a single binary label at three points. A label is shared by the sites listed in its `sites` array. Each integer refers to a row of `points`, starting at zero.

~~~json
{
  "points": [[0, 0], [3, 0], [3, 4]],
  "labels": [{"sites": [0, 1, 2], "dim": 2}],
  "cut": [0]
}
~~~

The perimeter is 12, so the planar width is 6. A binary label contributes one bit and has weight 6. Changing its dimension to 4 doubles the weight and raises the cut rank from 2 to 4. Omit `cut` to skip the exact rank computation. This can help if the product of crossing dimensions overflows a machine integer.

The output also includes the diameter, logarithms of the entry and support counts, a geometric median estimate and an upper estimate for $\chi$. Geometric values use floating point. See [geometry and stability](width.md).

## Compress a binary program

[wire.json](../examples/json/wire.json) has three bits. Bits 0 and 1 remain visible. Two equality gates constrain the hidden bit 2. Summing over bit 2 gives a single equality gate on bits 0 and 1.

- Each gate has 0 to 3 wire identifiers. Its data array has $2^k$ entries for $k$ identifiers. The first identifier is the most significant bit. Entries must be −1, 0 or 1.
- A visible bit can occur once in the gates. An internal bit can occur twice. Unconstrained internal bits are summed too.
- The entire output is the returned program multiplied by $2^{\text{exponent}}$. Keep this exponent when reusing a result. It can be nonzero even when the returned program has no gates.
- `verified` records an exact Zig comparison of the original and returned contractions using wide arithmetic. The operation estimates exclude search and verification. An unchanged program is a valid result.

See [compression](compression.md) for error certificates and the larger API.

## Run one retained digit

[digit.json](../examples/json/digit.json) reads two rail bits and compares them to source positions 3 and 1. The example uses positions in the order they are needed. Changing source bit 3 from 0 to 1 changes the answer from 1 to 0. Changing source bit 2 has no effect.

| Field | Meaning |
|---|---|
| graph | A program in the same format as the compression input. Its output pins are the rail bits followed by the side pins. |
| selectors, descriptors | Lists of signed shifts. Indices start at zero. Equal shifts can occur at different indices. |
| side_width, pins | Each pair has exactly this many pin expressions, in selector-major order. Each expression picks a source position or supplies a literal bit. |
| source, rails | Bit arrays. Each axis has two rail bits, negative endpoint first. |
| pair | The selector and descriptor indices to execute. |
| setting | The required old shift sum and the retained output exponent. |

For $E$ axes the retained interval is $-30E\le\text{shift}<20E$. The report rejects a pair when its shift sum differs from `old`. In this case the output has `matched` set to false and value zero. A matching pair returns the specified digit of the graph entry. The worker checks its RAM trace. The step and word counts describe one execution, excluding compilation.

[The worker API](report-worker.md) lets you reuse the compiled checks for different pairs, coordinates and source values.

## Evaluate your own source

[parity.json](../examples/json/parity.json) computes odd parity on three source bits. It uses the same graph and pin format as `plan` and `self`. The additional `source` array is required by `eval`. It can have any length that covers the requested source positions. Changing the first bit from 1 to 0 changes the answer from 1 to 0. The command compiles all retained settings and checks the comparison on every coordinate. It skips physical RAM replay.

The optional `coordinate` selects one output entry to print. It defaults to zero. Flatten the rail bits in graph pin order, most significant bit first. With one axis, coordinates 0, 1, 2 and 3 mean 00, 01, 10 and 11.

Each value is a list of signed powers of two. An empty list means zero. For example, `[{"exp":-2,"sign":1},{"exp":1,"sign":-1}]` means 1/4 − 2. The output obeys `reduced - zhat = high + low`. Here `zhat` is the original graph sum and `reduced` is the retained sum.

## Plan and verify a controller

Both commands take the [same input](../examples/json/self.json). Supply the graph, selectors, descriptors, side_width and pins from the digit format. Replace source, rails, pair and setting with a positive integer `axes`. The graph must expose exactly twice that number of rail bits followed by the side pins. Source indices refer to the controller's 256-bit image.

1. Run `plan` first. It generates all nonzero retained settings and sizes the tape. Check the three flags under `within_limits`. A false value identifies a budget that would stop replay.
2. Run `self` for physical execution. It checks the counts against the plan, compares the compressed graph and replays the RAM. Inspect `identity_verified` and `execution.self_applied`. At the selected coordinate the value of `z` equals `identity` plus `entry.reduced`. The example selects coordinate 2, where the retained contribution is one.

See [finite second pass](second-pass.md) for an explanation of each count, a Zig example and the scope of the verification.

## Choose a compilation method

Set the optional `lowering` field in the JSON input for `plan`, `self` or `eval`. Changing the method can affect counts and runtime. The compiler skips zero columns and shares identical tables.

| Method | How a retained digit is represented |
|---|---|
| `cover` | Default. Fix a prefix of the relevant pins and use one final table on up to three pins. |
| `words` | Compare every relevant bit for each accepting word. Each setting contains only unary gates. |
| `tree` | Use one public setting with internal witness bits when needed. Check `plan` for the assignment count before running. |

In [parity.json](../examples/json/parity.json), `words` emits four settings with three gates each. Change it to `cover` to obtain the same value from one three-input gate. The Zig modes drop irrelevant pins. The [general Lean construction](platform.md#a-common-board-for-boolean-functions-of-the-source) uses the entire source word.

## Limits and troubleshooting

The CLI accepts up to 256 points, 1,024 labels and 16 program bits with at most 512 gates. Compression defaults to 12 output pins, eight search orders and a contraction bound of one million operations. The digit compiler separately limits the graph, truth table, pairs, search and worker. A limit error gives no conclusion about whether a smaller implementation exists. Use [the Zig API](getting-started.md#use-atg-zig-in-another-project) to set budgets for a larger problem.

Run `zig build smoke` to check all six commands and error handling. For the independent Lean checks see [verification](../verify/README.md).

[Documentation](README.md) · [Project overview](../README.md)
