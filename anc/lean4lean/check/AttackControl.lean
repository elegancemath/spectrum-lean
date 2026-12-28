-- An intentionally ill-typed test image. The source project and the good image are read-only.
import Lean.CoreM
open Lean
def main : IO Unit := do
  let (m, _) ← readModuleData "SpectrumProof.olean"
  let some i := m.constNames.idxOf? `Paper.theoremOne | throw (IO.userError "no target")
  unless m.constNames.contains `True.intro do throw (IO.userError "no True.intro")
  let .thmInfo th := m.constants[i]! | throw (IO.userError "not a theorem")
  unless th.type == mkConst `Paper.TheoremOne do throw (IO.userError "wrong type")
  let bad := ConstantInfo.thmInfo { th with value := mkConst `True.intro }
  saveModuleData "WrongProof.olean" `WrongProof { m with constants := m.constants.set! i bad }
  IO.println "Control only: changed value of Paper.theoremOne to True.intro, kept Paper.TheoremOne type"
