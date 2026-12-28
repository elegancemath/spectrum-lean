-- Diagnostic only. Read an already checked image and inspect the checker result
-- before formatting. The original fresh replays and both images stay unchanged.
import Lean4Lean.Environment
import Lean.CoreM
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `SpectrumProof}] {} (trustLevel := 0) fun env => do
    let name := `Paper.theoremOne
    let some (.thmInfo good) := env.find? name | throw (IO.userError "no theorem in valid image")
    let (badImage, _) ← readModuleData "WrongProof.olean"
    let some i := badImage.constNames.idxOf? name | throw (IO.userError "missing test target")
    let .thmInfo bad := badImage.constants[i]! | throw (IO.userError "test target is not a theorem")
    unless good.type == mkConst `Paper.TheoremOne &&
           bad == { good with value := mkConst `True.intro } do
      throw (IO.userError "unexpected change to theorem")
    let aliasName := `SpectrumDiagnostic.checkTarget
    if (env.find? aliasName).isSome then throw (IO.userError "alias is occupied")
    let add := fun (v : TheoremVal) =>
      Lean4Lean.addDecl env.toKernelEnv (.thmDecl { v with name := aliasName }) true
        (fuel := { recDepth := 2000000 })
    match add good with
    | .error _ => throw (IO.userError "original proof was rejected")
    | .ok _ => IO.println "Original term accepted under a fresh name in the loaded environment."
    match add bad with
    | .ok _ => throw (IO.userError "altered proof was accepted")
    | .error (.declTypeMismatch _ (.thmDecl v) inferred) =>
      unless v.name == aliasName && v.type == good.type &&
             v.value == mkConst `True.intro && inferred == mkConst `True do
        throw (IO.userError "wrong mismatch data")
      IO.println "Altered term rejected by Lean4Lean.addDecl with declTypeMismatch."
      IO.println "Inferred True. Expected Paper.TheoremOne. No pretty printer used."
      IO.println "PASS"
    | .error _ => throw (IO.userError "rejection had a different cause")
