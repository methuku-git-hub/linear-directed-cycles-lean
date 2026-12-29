# Local verification of Theorems 1.2 and 1.1

The two declarations in [comparator.json](comparator.json) are `CycleGap.linear` and `CycleGap.perimeter`. The [Challenge](CycleGap/Challenge.lean) states both with Mathlib imports alone. The [Solution](CycleGap/Solution.lean) imports the proof library. A cyclic embedding witnesses each cycle, and the second theorem bounds the order of every competing embedding.

## Checks

The local toolchain was Lean 4.35.0 on macOS arm64, Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The pinned Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [Lake manifest](lake-manifest.json) pins nine Git dependencies. The 1,049 required modules of DirectedCycles are included as source files. Each matches the Git blob at [the pinned earlier revision](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/tree/16f43c7731a2d973e989c5e9006b62088dd3068d/directed-cycles-lean/DirectedCycles).

* The build compiled both targets and the library. Each of the two statements in the Challenge intentionally generates a placeholder warning. The proof modules are independent of the Challenge.
* [Audit.lean](Audit.lean) reports axiom dependencies of 2,455 named declarations, including both exported theorems. [CheckLibrary.lean](scripts/CheckLibrary.lean) checks the 1,381 project modules and the 1,049 imported modules, including generated and private declarations. It prints the declaration and theorem counts for the whole set. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two audits overlap.
* Fresh replay of `CycleGap.Solution` and its imports passed in an empty Lean environment.
* Local Comparator matched both exported statements and checked their axiom dependencies. Lean, con-ron and NanoDa accepted the solution export. The con-ron run reported 75,746 declarations accepted in verified mode. Its count includes dependencies of the comparison targets. It counts a different set from either project audit.
* The local comparison used pre-exported files with Comparator's sandbox disabled. This machine lacks the Linux Bubblewrap sandbox. This check does not authenticate a remote commit or establish a Palomar verification, review or registration.

## Reproduce the build and fresh replay

From a clean checkout with the pinned Lean toolchain, run

```sh
lake exe cache get
sh scripts/check.sh --fresh
```

The script builds the Challenge, Solution and full library. It checks the comparison names and statement text, audits the proof declarations, then runs `lake env leanchecker --fresh --verbose CycleGap.Solution`. This last command replays the solution and all imported constants in an empty environment. The two proof targets import the same library, so one replay covers both.

On a Linux system with Bubblewrap and user namespaces, use the standard sandboxed command to compare the source modules.

```sh
lake comparator --config comparator.json
```

## Local export record

The following hashes identify the files used in the local comparison. This comparison originally ran with DirectedCycles fetched at the pinned revision. Packaging those same modules locally leaves the two target files and comparison configuration unchanged. Export hashes can depend on the exact exporter, order of targets and build environment.

| File | SHA-256 |
| --- | --- |
| `CycleGap/Challenge.lean` | `81ee6990a628b2c0fcb256dc753ece1e8f2ca2d4edc427666d7c46694f36016f` |
| `CycleGap/Solution.lean` | `03f52e71a1b5156a46e7c9c411c18c54f91a52f033bfdf0cdcf0a3c3614d423d` |
| `comparator.json` | `67d4190d3716e9826bbc40a04b70a05aee1af05d7ae5113f94bd78528b1b4baa` |
| Challenge export | `e60be6e3b2c4be9b2a1d54f575a6a3d5a970463c130df7a7a154e67c5ad0be2a` |
| Solution export | `a5a7e642894fdf7f53c6f71cf872155bd742f3b19a5fa4405b5bc37a5db9ebd8` |

For the supplementary local run, the two exports used Lean's `leanexport` 3.1.0. The extra targets are the built-ins, allowed axioms and primitives compared by [Lake at this revision](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lean/lake/Lake/CLI/Check.lean#L477-L537). The commands below reproduce the export order in a POSIX shell after the build. They write only to a new temporary directory.

```sh
workdir=$(mktemp -d)
set -- Quot Quot.mk Quot.lift Quot.ind CycleGap.linear CycleGap.perimeter \
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft \
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String \
  String.mk Char optParam autoParam semiOutParam outParam
lake env leanexport CycleGap.Challenge -- "$@" > "$workdir/challenge.ndjson"
lake env leanexport CycleGap.Solution -- "$@" > "$workdir/solution.ndjson"
```

The supplementary comparator run used a temporary copy of `comparator.json` with an extra `external_kernels` mapping for `nanoda_bin` and `con-ron`. The committed configuration uses only the four standard fields for Palomar. For trusted local exports the equivalent comparison with the two additional kernels is

```sh
python3 - "$workdir/local.json" <<'PY'
import json, pathlib, sys
config = json.loads(pathlib.Path("comparator.json").read_text())
config["external_kernels"] = {"nanoda": ["nanoda_bin"], "con-ron": ["con-ron"]}
pathlib.Path(sys.argv[1]).write_text(json.dumps(config, indent=2))
PY
lake comparator --config "$workdir/local.json" \
  --challenge-from-export "$workdir/challenge.ndjson" \
  --solution-from-export "$workdir/solution.ndjson"
```

The actual macOS invocation additionally used `--inadvisably-no-sandbox` on these locally produced exports. Keep the sandbox enabled when checking untrusted inputs. The standard sandboxed comparison builds the modules directly from the project.
