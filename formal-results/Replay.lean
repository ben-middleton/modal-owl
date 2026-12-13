import Lean
import Lean.Replay
/-!
Rebuild the safe, total declarations in dependency order. Start with the
standard library alone. Each module sees only declarations already checked
by this replay, including shared equation lemmas. Check all transitive
axiom dependencies in the rebuilt environment. Audit.lean also reports
them separately for each named result.
-/
open Lean

/-- Compare the imported modules to the actual source trees. A module
omitted from a root import would otherwise silently evade both checks.
Run from the package directory, just as for lake build. -/
def coverage (modules : Array Name) : IO Unit := do
  let mut found : Std.HashSet Name := {}
  for folder in ["ModalEL", "ModalDL"] do
    let dir := System.FilePath.mk folder
    let paths := (← dir.walkDir).push (dir.withExtension "lean")
    for path in paths do
      if path.extension != some "lean" then continue
      unless ← path.pathExists do throw (IO.userError s!"Missing source {path}")
      let m := (String.intercalate "." (path.withExtension "").components).toName
      unless modules.contains m do
        throw (IO.userError s!"Source {path} is missing from the root imports")
      found := found.insert m
  for m in modules do
    unless found.contains m do throw (IO.userError s!"Module {m} has no source file")
  IO.println s!"All {found.size} project modules are in the import closure."

/-- Only skip the code-generation helpers of the pinned Lean release.
Unexpected unsafe or partial declarations require investigation. -/
def compilerHelper (ci : ConstantInfo) : Bool := Id.run do
  unless ci.name.isInternal do return false
  let .str _ s := ci.name | return false
  let suffixNum (stem : String) := s.startsWith stem && (s.drop stem.length).isNat
  match ci with
  | .defnInfo _ => return (ci.isUnsafe && suffixNum "_cstage") ||
      (ci.isPartial && s == "_unsafe_rec")
  | .axiomInfo _ => return ci.isUnsafe && (suffixNum "_spec_" || suffixNum "_elambda_")
  | _ => return false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ModalEL}, {module := `ModalDL}] {} (trustLevel := 0)
  let project (m : Name) := (`ModalEL).isPrefixOf m || (`ModalDL).isPrefixOf m
  coverage (env.header.moduleNames.filter project)
  let mut base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let mut countEL := 0
  let mut countDL := 0
  let mut shared := 0
  let mut skipped := 0
  let mut deps : CollectAxioms.State := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless project m do continue
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless compilerHelper ci do
          throw (IO.userError s!"Unexpected unsafe or partial declaration {ci.name}")
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected axiom {ci.name}")
      if let some prev := base.constants.find? ci.name then
        unless prev.type == ci.type && prev.levelParams == ci.levelParams &&
            prev.value? true == ci.value? true do
          throw (IO.userError s!"Conflicting declaration {ci.name}")
        shared := shared + 1
        continue
      cs := cs.insert ci.name ci
    let checked ← base.replay cs
    -- Reset the elaborator’s private-name index between modules.
    base := Environment.ofKernelEnv checked.toKernelEnv
    for (n, _) in cs do
      unless base.constants.contains n do throw (IO.userError s!"Missing {n}")
    -- Share the visited set across all roots, including helper lemmas.
    deps := (((cs.toList.forM fun (n, _) => CollectAxioms.collect n).run base).run deps).2
    if (`ModalDL).isPrefixOf m then countDL := countDL + cs.size
    else countEL := countEL + cs.size
    IO.println s!"{m}: replayed {cs.size} declarations."
  if countDL == 0 || countEL == 0 then throw (IO.userError "Missing project declarations")
  for dep in deps.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
      throw (IO.userError s!"Unexpected transitive axiom {dep}")
  IO.println s!"Transitive axioms across the replayed declarations: {deps.axioms}."
  IO.println s!"Skipped {skipped} compiler-generated unsafe or partial declarations."
  IO.println s!"ModalEL {countEL}, ModalDL {countDL}, shared declarations reused {shared}."
  IO.println s!"Replayed {countEL + countDL} safe, total declarations, no project axioms among them."
