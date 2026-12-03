import Lean
import AxiomCore

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut compiled : Nat := 0
  let mut found : NameSet := {}
  for (name, info) in env.constants.toList do
    if (`AxiomCore).isPrefixOf name then
      if info.isUnsafe then
        -- Lean generates unsafe code-generation helpers (ctorIdx._impl, etc.).
        -- Kernel-checked definitions cannot depend on unsafe declarations.
        compiled := compiled + 1
        continue
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "user axiom in metatheory: {name}"
      | _ => pure ()
      let axioms ← collectAxioms name
      for ax in axioms do
        if ax != ``propext && ax != ``Quot.sound then
          throwError "forbidden axiom {ax} in {name}"
        found := found.insert ax
  logInfo m!"Audited {count} kernel declarations ({compiled} compiler helpers excluded). Foundational axioms used: {found.toList}"

#print axioms AxiomCore.FirstOrder.soundness
#print axioms AxiomCore.FirstOrder.Formula.eval_schemaInst
#print axioms AxiomCore.Hereditary.hsub
#print axioms AxiomCore.Hereditary.eval_hsub
#print axioms AxiomCore.Hereditary.eval_simultaneous
#print axioms AxiomCore.Hereditary.hsub_normal
#print axioms AxiomCore.Hereditary.simultaneous_normal
