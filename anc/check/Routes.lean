-- Article I. Proof-dependency audit adapted from the Spectrum ReplayPair checker.
-- The empty-kernel check for all targets, including these two, is in Replay.lean.
import Lean.CoreM
import Lean.Replay
open Lean

def deps (env : Environment) (root : Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := [root]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let k := todo.head!
    todo := todo.tail!
    if seen.contains k then continue
    let some ci := env.find? k | throw (IO.userError s!"Missing {k}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial: {k}")
    if let .axiomInfo _ := ci then
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throw (IO.userError s!"Unexpected axiom {k}")
    seen := seen.insert k ci
    if seen.size % 50000 == 0 then IO.eprintln s!"Reached {seen.size} at {root}"
    for n in ci.getUsedConstantsAsSet do
      todo := n :: todo
    if let .inductInfo ii := ci then todo := ii.all ++ todo
  return seen

def checked (lookup : Name → Option ConstantInfo) (n : Name) (goal : Expr) : IO Unit := do
  let some (.thmInfo t) := lookup n | throw (IO.userError s!"Missing theorem {n}")
  unless t.type == goal do throw (IO.userError s!"Wrong type at {n}")
  IO.println s!"type OK {n}"

def contracts : List Name := [`Paper.TheoremOne, `Paper.exponent,
  `ExternalCheck.Statement, `ExternalCheck.rate, `ExternalCheck.required, `ExternalCheck.magnitude]

def expected := `OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.viaExact
def primary := `Paper.theoremOne
def other := `Paper.main
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Paper}] {} fun env => do
      for n in contracts do
        let some (.defnInfo _) := env.find? n | throw (IO.userError s!"Missing definition {n}")
        let some i := env.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
        let m := env.header.moduleNames[i.toNat]!
        unless [`Printed,`Challenge].contains m do throw (IO.userError s!"Unexpected origin {m}")
        IO.println s!"contract {n} in {m}"
      checked (fun k => env.find? k) primary (mkConst `Paper.TheoremOne)
      checked (fun k => env.find? k) `Paper.positivePower (mkConst `ExternalCheck.required)
      (← IO.getStdout).flush
      let a ← deps env primary
      let b ← deps env other
      unless a.contains `Compact29.checked && a.contains `ELEGANCEMu.verified &&
          !a.contains expected && b.contains expected && !b.contains primary do
        throw (IO.userError "Missing intended derivation or cross-dependency")
      let mut both := a
      for (k,v) in b do
        both := both.insert k v
      let mut rows := #[]
      for (k,_) in both do
        let some i := env.getModuleIdxFor? k | throw (IO.userError s!"Source missing for {k}")
        let m := env.header.moduleNames[i.toNat]!
        if b.contains k && [`Finite25.Result,`Finite25.Certificate,`Compact29].contains m then
          throw (IO.userError s!"Exact-spectrum proof uses {m}")
        let ms := m.toString
        if ms.startsWith "OAI." || ms.startsWith "Finite25." || ms.startsWith "MuAdd." ||
            ["Compact29","Printed","Challenge","Exact","Timeline","Paper"].contains ms then
          let tag := if b.contains k then (if a.contains k then "both" else "exact") else "primary"
          rows := rows.push (tag ++ "\t" ++ ms ++ "\t" ++ k.toString)
      if let some out := args.head? then
        IO.FS.writeFile out ("route\tmodule\tdeclaration\n" ++ String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
      IO.println s!"primary {a.size}"
      IO.println s!"exact {b.size}"
      IO.println s!"common {a.size+b.size-both.size}"
      IO.println s!"union {both.size}"
      IO.println "OK"
