-- Article I, 27 December 2026. Adapted from ReplayPaper and the final replay utility.
import Lean.CoreM
import Lean.Replay
open Lean

/- Standalone verification tool. No project import during elaboration.
   Follow the proof term through opaque definitions, inductive families and constructors.
   Replay the resulting declarations in an empty Lean kernel. -/
-- Multiple roots for the article, including the new inversion and existence statements.
def targets : List Name := [
  `Paper.theoremOne,
  `Paper.positivePower,
  `Paper.timeline,
  `Paper.seven,
  `ELEGANCEMu.verified,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.inputs_constructed,
  `Compact29.checked,
  `ELEGANCEMu.closed,
  `Paper.obstruction,
  `Paper.main,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper.resolution,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper.invert,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper.identify,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper.simultaneous]

def target : Name := `Paper.theoremOne
def contract : Name := `Paper.TheoremOne

def collect (env : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut stack := targets
  let mut found : Std.HashMap Name ConstantInfo := {}
  while !stack.isEmpty do
    let k := stack.head!
    stack := stack.tail!
    if found.contains k then continue
    let some ci := env.find? k | throw (IO.userError s!"Missing {k}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial: {k}")
    if let .axiomInfo _ := ci then
      IO.println s!"axiom {k}"
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throw (IO.userError s!"Unexpected axiom {k}")
    found := found.insert k ci
    if found.size % 25000 == 0 then IO.eprintln s!"collected {found.size}"
    for n in ci.getUsedConstantsAsSet do
      stack := n :: stack
    if let .inductInfo info := ci then stack := info.all ++ stack
  return found

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  IO.eprintln "importing certificate"
  Lean.withImportModules #[{module := `Paper}] {} fun env => do
    let some (.thmInfo proof) := env.find? target | throw (IO.userError "Expected theorem")
    unless proof.type == mkConst contract do throw (IO.userError "Statement mismatch")
    let some (.defnInfo _) := env.find? contract | throw (IO.userError "Expected definition")
    IO.eprintln "tracing proof"
    let cs ← collect env
    IO.println s!"target {target} : {contract}"
    IO.println s!"declarations {cs.size}"
    (← IO.getStdout).flush
    let mut grouped : Std.HashMap String Nat := {}
    let mut report := #[]
    let mut special := #[]
    for (k,_) in cs do
      let some i := env.getModuleIdxFor? k | throw (IO.userError s!"Source missing for {k}")
      let m := env.header.moduleNames[i.toNat]!.toString
      grouped := grouped.insert m (grouped.getD m 0 + 1)
      let l := m ++ "\t" ++ k.toString
      if ["kummer","schanuel","monodrom","periodrelation","periodbounds"].any (fun t => l.toLower.contains t) then
        special := special.push l
      if m.startsWith "OAI." || m.startsWith "Finite25." || m.startsWith "MuAdd." ||
          ["Compact29","Printed","Challenge","Exact","Timeline","Paper"].contains m then
        report := report.push (m ++ "\t" ++ k.toString)
    IO.println s!"modules {grouped.size}"
    if let some d := args.head? then
      let ms := grouped.toArray.map (fun (m,n) => m ++ "\t" ++ toString n)
      IO.FS.writeFile (d ++ "/modules.tsv") (String.intercalate "\n" (ms.qsort (· < ·)).toList ++ "\n")
      IO.FS.writeFile (d ++ "/special.tsv") (String.intercalate "\n" (special.qsort (· < ·)).toList ++ "\n")
      IO.FS.writeFile (d ++ "/project.tsv") (String.intercalate "\n" (report.qsort (· < ·)).toList ++ "\n")
    IO.println "replay from an empty kernel"
    (← IO.getStdout).flush
    let kernel ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    for k in targets do
      let some (.thmInfo before) := env.find? k | throw (IO.userError s!"No theorem {k}")
      let some (.thmInfo after) := kernel.find? k | throw (IO.userError s!"No replay {k}")
      unless after.type == before.type do throw (IO.userError s!"Changed type for {k}")
      IO.println s!"checked {k}"
    IO.println "OK"
