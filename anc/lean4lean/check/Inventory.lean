import Lean.CoreM
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Paper}] {} (trustLevel := 0) fun env => do
    let mut n := 0
    let mut safe := 0
    let mut ctorRec := 0
    let mut skipMutual := 0
    let mut modCounts : Std.HashMap Name Nat := {}
    for (k,c) in env.constants.map₁ do
      n := n+1
      if c.isUnsafe || c.isPartial then continue
      safe := safe+1
      match c with
      | .ctorInfo _ | .recInfo _ => ctorRec := ctorRec + 1
      | .inductInfo v => if v.all.head? != some k then skipMutual := skipMutual+1
      | _ => pure ()
      let some idx := env.getModuleIdxFor? k | throw (IO.userError "unknown module")
      let m := env.header.moduleNames[idx.toNat]!
      modCounts := modCounts.insert m (modCounts.getD m 0 + 1)
    IO.println s!"total constants {n}"
    IO.println s!"imported modules {env.header.moduleNames.size}"
    IO.println s!"eligible records {safe}"
    IO.println s!"skipped unsafe/partial {n-safe}"
    IO.println s!"generated constructors and recursors {ctorRec}"
    IO.println s!"grouped inductive records {skipMutual}"
    IO.println s!"expected addDecl calls {safe-ctorRec-skipMutual}"
    IO.println s!"modules contributing eligible records {modCounts.size}"
