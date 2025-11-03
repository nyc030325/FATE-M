import Lake
open Lake DSL

package "FATE-M" where
  -- add package configuration options here

lean_lib «FATEM» where
  -- add library configuration options here

@[default_target]
lean_exe "fate-m" where
  root := `Main

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.10.0"
