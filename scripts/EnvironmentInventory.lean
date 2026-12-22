import GammaKaltonWeis
import Batteries.Tactic.Lint.Basic

/-! Prints every declaration of the library recorded in the compiled environment, except automatic
declarations and the projections, constructors and recursors of structures. -/

open Lean Elab Command

run_cmd liftCoreM do
  let env ← getEnv
  let mut names : Array (Nat × Nat × Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      if (`GammaKaltonWeis).isPrefixOf env.header.moduleNames[i.toNat]! then
        if n.isInternalDetail || env.isProjectionFn n || env.isConstructor n || isRecCore env n then
          continue
        if ← Batteries.Tactic.Lint.isAutoDecl n then continue
        if let some r ← findDeclarationRanges? n then
          names := names.push (i.toNat, r.range.pos.line, n)
  let sorted := names.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  for (i, _, n) in sorted do
    IO.println s!"DECL {env.header.moduleNames[i]!} {n}"
