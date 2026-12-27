/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Compile-time axiom, shared `UpstreamDefs` / `Challenge` definition-body parity,
and kernel `Expr` type parity audit (`Challenge` vs `Solution`,
`0 sorryAx`, `0 Lean.ofReduceBool`).
-/
module

import all UpstreamDefs
import all Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``ComplexityTheory.coP_eq_P,
    ``StableFieldConjecture.isStableRing_of_isAlgClosed
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let envS := (← getEnv).setExporting false
  initSearchPath (← findSysroot)
  let envCRaw ← importModules #[
    { module := `UpstreamDefs, importAll := true },
    { module := `Challenge, importAll := true }
  ] {} (loadExts := false)
  let envC := envCRaw.setExporting false

  let some upModIdxC := envC.getModuleIdx? `UpstreamDefs
    | throwError "Missing module index for UpstreamDefs in Challenge environment"
  let some chalModIdxC := envC.getModuleIdx? `Challenge
    | throwError "Missing module index for Challenge in Challenge environment"

  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    let some ciS := envS.find? thm
      | throwError m!"Missing {thm} in Solution environment"
    let some ciC := envC.find? thm
      | throwError m!"Missing {thm} in Challenge environment"
    if ciC.levelParams != ciS.levelParams then
      throwError m!"LevelParams mismatch for {thm}: {ciC.levelParams} vs {ciS.levelParams}"
    if !(ciC.type == ciS.type) then
      throwError m!"Kernel Expr type mismatch for {thm}:\nChallenge: {ciC.type}\nSolution:  {ciS.type}"

  -- Verify exact kernel definition-body parity across all shared `UpstreamDefs` and non-theorem `Challenge` constants
  let mut checkedDefs : Nat := 0
  for (nm, ciC) in envC.constants.toList do
    let modIdx? := envC.getModuleIdxFor? nm
    if (modIdx? == some upModIdxC || modIdx? == some chalModIdxC) && !targets.contains nm then
      checkedDefs := checkedDefs + 1
      let some ciS := envS.find? nm
        | throwError m!"Missing shared UpstreamDefs/Challenge constant in Solution: {nm}"
      if ciC.levelParams != ciS.levelParams then
        throwError m!"LevelParams mismatch on {nm}"
      if !(ciC.type == ciS.type) then
        throwError m!"Kernel type mismatch on {nm}"
      match ciC, ciS with
      | .defnInfo dvC, .defnInfo dvS =>
        if !(dvC.value == dvS.value) then
          throwError m!"Kernel definition-body mismatch on {nm}"
      | .thmInfo _, .thmInfo _ => pure ()
      | .opaqueInfo _, .opaqueInfo _ => pure ()
      | .thmInfo _, .opaqueInfo _ =>
        if (nm.toString.splitOn "._proof_").length <= 1 then
          throwError m!"ConstantInfo thm/opaque mismatch on non-auxiliary constant {nm}"
      | .opaqueInfo _, .thmInfo _ =>
        if (nm.toString.splitOn "._proof_").length <= 1 then
          throwError m!"ConstantInfo opaque/thm mismatch on non-auxiliary constant {nm}"
      | .inductInfo ivC, .inductInfo ivS =>
        if ivC.ctors != ivS.ctors || ivC.numParams != ivS.numParams then
          throwError m!"Kernel inductive mismatch on {nm}"
      | .ctorInfo cvC, .ctorInfo cvS =>
        if cvC.induct != cvS.induct || cvC.numFields != cvS.numFields then
          throwError m!"Kernel constructor mismatch on {nm}"
      | .recInfo _, .recInfo _ => pure ()
      | _, _ => throwError m!"ConstantInfo kind mismatch on {nm}"

  logInfo m!"[AUDIT PASS] Both theorems verified: exact Challenge/Solution kernel Expr type parity, {checkedDefs} shared UpstreamDefs/Challenge definitions body-matched, and standard axioms only."

#check ComplexityTheory.coP_eq_P
#check StableFieldConjecture.isStableRing_of_isAlgClosed
#print axioms ComplexityTheory.coP_eq_P
#print axioms StableFieldConjecture.isStableRing_of_isAlgClosed
