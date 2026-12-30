import Lake
open Lake DSL

package «CircuitCodes» where
  -- Pure Init-only formalization: zero external dependencies, zero Mathlib.

@[default_target]
lean_lib «CircuitCodes» where
  roots := #[`CircuitCodes]
