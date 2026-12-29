import Lake
open Lake DSL
package linearDirectedCycles where
  moreLeanArgs := #["-DautoImplicit=false"]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"
lean_lib DirectedCycles where
  globs := #[.submodules `DirectedCycles]

@[default_target] lean_lib LinearCycles

lean_lib CycleGap where
  roots := #[`CycleGap.Challenge, `CycleGap.Solution]
