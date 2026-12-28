import Lake
open Lake DSL
package linearDirectedCycles where
  moreLeanArgs := #["-DautoImplicit=false"]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"
require directedCycles from git
  "https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs.git" @
  "16f43c7731a2d973e989c5e9006b62088dd3068d" / "directed-cycles-lean"
@[default_target] lean_lib LinearCycles

lean_lib CycleGap where
  roots := #[`CycleGap.Challenge, `CycleGap.Solution]
