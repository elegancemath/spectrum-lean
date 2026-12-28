-- Spectrum. Produce an import-free image of the dependency closure for the stock Lean4Lean CLI.
-- The roots and dependency walk follow the article's checker. No replay or proof substitutions.
import Lean.CoreM
import Lean.Util.FoldConsts
open Lean
deriving instance BEq for InductiveVal
deriving instance BEq for QuotKind
deriving instance BEq for QuotVal
deriving instance BEq for ConstantInfo
def targets : List Name := [
  `FinalReview.convention,
  `FinalReview.printed,
  `FinalReview.decimal,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.widths,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.common,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.together,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.nonvacuous,
  `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.twoDeckBounds,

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


abbrev Catalog := Std.HashMap Name ConstantInfo
def extend (env : Environment) (roots : List Name) (base : Catalog := {}) : IO Catalog := do
  let mut stack := roots
  let mut found := base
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
    for n in ci.getUsedConstantsAsSet do
      stack := n :: stack
    if let .inductInfo info := ci then stack := info.all ++ stack
  return found

def writeImage (mod : Name) (cs : Catalog) : IO Unit := do
  let fname : System.FilePath := mod.toString ++ ".olean"
  let arr := cs.toArray.map Prod.snd
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := arr.map (·.name),
    constants := arr, extraConstNames := #[], entries := #[] }
  saveModuleData fname mod data
  let (raw, _) ← readModuleData fname
  unless raw.imports.isEmpty && raw.entries.isEmpty && raw.extraConstNames.isEmpty &&
         raw.constants == data.constants && raw.constNames == data.constNames do
    throw (IO.userError "Round trip mismatch")
  IO.println s!"{mod} round trip OK: {cs.size} constant records, 0 imports, 0 extensions"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `ReviewChecks}] {} (trustLevel := 0) fun env => do
    let some (.thmInfo proof) := env.find? target | throw (IO.userError "Expected theorem")
    unless proof.type == mkConst contract do throw (IO.userError "Statement mismatch")
    let some (.defnInfo _) := env.find? contract | throw (IO.userError "Expected definition")
    let primary ← extend env [target]
    IO.println s!"primary {target} : {contract} ({primary.size} records)"
    let paper ← extend env (targets.drop 8) primary
    IO.println s!"article {paper.size} records"
    let cs ← extend env (targets.take 8) paper
    IO.println s!"with independent restatement and review {cs.size} records"
    unless primary.size == 109500 && paper.size == 109554 && cs.size == 109565 do
      throw (IO.userError "Unexpected closure size")
    let mut rows := #[]
    let mut modules : NameSet := {}
    for (k,ci) in cs do
      let some i := env.getModuleIdxFor? k | throw (IO.userError s!"Source missing for {k}")
      let m := env.header.moduleNames[i.toNat]!
      modules := modules.insert m
      let scope := if primary.contains k then "primary" else if paper.contains k then "paper" else "review"
      let kind := match ci with
        | .thmInfo _ => "theorem" | .inductInfo _ => "inductive" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .recInfo _ => "recursor" | .quotInfo _ => "quotient"
        | .ctorInfo _ => "constructor" | .defnInfo _ => "definition"
      rows := rows.push s!"{scope}\t{kind}\t{m}\t{k}"
    IO.println s!"modules {modules.toList.length}"
    IO.FS.writeFile "closure.tsv" (String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
    for k in targets do
      let some (.thmInfo _) := cs[k]? | throw (IO.userError s!"Missing theorem {k}")
      IO.println s!"root {k}"
    writeImage `SpectrumProof cs
    IO.println "OK"
