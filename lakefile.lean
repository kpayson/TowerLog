import Lake
open Lake DSL

package towerlog

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.26.0"

@[default_target]
lean_lib TowerLog where
  globs := #[.submodules `TowerLog]
