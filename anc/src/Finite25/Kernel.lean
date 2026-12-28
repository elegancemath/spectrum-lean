module
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
public import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
public import OAI.NumberTheory.Transcendence.Curves.Localization.Packet

public section
namespace OAI.NumberTheory.Transcendence.Finite25
open Curves.Kernel Curves.Continuation

theorem kernel : KernelClaim :=
  @KernelClaim.assemblyStep (@CarrierClaim.assemblyStep)

end OAI.NumberTheory.Transcendence.Finite25
