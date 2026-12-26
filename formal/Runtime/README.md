# Standard-library interface models

The four modules extend the pinned Aeneas formatting interface. They retain
arguments, formatter options, writer state, partial output on failure and
pretty-print indentation. For these methods, absent width and explicit zero
have the same rendering behavior.

From the repository root, prepare the runtime for the
[160-v1 source checker](../V160/README.md#reproduction).

```sh
python3 -I scripts/prepare_rust_runtime.py --runtime /absolute/path/to/runtime --stdlib-model
```

Preparation preserves the stock runtime and builds the four allowed modules
and their importers in `stdlib-model`. The model manifest records the original
and replacement source hashes. The model is trusted. The historical 144-bit
formatting proofs apply only to their pinned sources.

The replacements for `Core/Fmt.lean`, `Scalar/Display.lean` and
`Scalar/Fmt.lean` modify the pinned Aeneas sources under the
[Apache 2.0 license](LICENSE-APACHE). The new `Core/FmtModel.lean` defines
the observable values and writer effects.
