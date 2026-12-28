import Lake
open Lake DSL

package «lean4-lowram-kernel-kit» where
  -- Enforce 4 GB max RAM and 1 thread per Lean worker so builds remain safe on 16 GB machines.
  weakLeanArgs := #["-M", "4096", "-j", "1"]

lean_lib Spec where
  roots := #[`Spec]

lean_lib Challenge where
  roots := #[`Challenge]

lean_lib KernelKit where
  roots := #[`KernelKit]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

lean_lib SanityChecks where
  roots := #[`SanityChecks]
