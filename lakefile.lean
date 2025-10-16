import Lake
open Lake DSL

package "BFS-Prover-V2" where
  -- add package configuration options here

lean_lib «BFSProverV2» where
  -- add library configuration options here

@[default_target]
lean_exe "bfs-prover-v2" where
  root := `Main

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.10.0"
