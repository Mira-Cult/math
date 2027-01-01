import PRALogic.CompactProtocolFixture

/-! Byte-for-byte tokens emitted by the actual constructive protocol builder.
Kernel validation of the materialized stream avoids reducing the producer
while checking. The builder runtime test compares its own output. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Aperture.PRA.Object.Certificates.Compact.ProtocolFixture
open Aperture.PRA.Object.Automation

def protocolTokens : List Nat := [
  1,10,2,1,0,1,0,0,2,3,2,0,1,2,3,1,2,3,0,3,3,3,3,5,
  3,6,4,4,7,3,3,1,1,3,32,0,0,1,0,1,0,1,2,0,1,1,1,2,
  1,8,2,2,0,1,3,3,2,0,4,1,9,3,2,0,4,1,1,1,5,1,1,1,
  4,1,4,1,0,0,2,1,8,2,10,0,1,9,3,10,0,11,1,1,1,10,1,8,
  2,13,0,1,3,3,13,0,14,1,9,3,13,0,14,1,1,1,15,1,1,1,14,1,
  5,3,11,10,0,1,3,3,11,10,0,1,6,3,11,10,0,1,3,3,19,20,21,1,
  7,3,11,10,0,1,3,3,10,0,11,1,1,1,24,1,1,1,11,0,1,1,8,2,
  0,27,1,9,3,0,27,28,1,8,2,27,0,1,9,3,27,0,30,5,0,1,3,0,
  12,3,0,29,3,0,31,3,2,0,3,3,1,0,2,1,0,0,32,10,0,1,1,3,
  3,2,0,4,0,9,0,2,3,2,0,4,0,5,0,1,1,5,1,4,1,1,4,0,
  6,7,8,2,0,2,11,0,4,7,1,0,0,8,0,1,0,0,4,0,4,9,2,2,
  4,5,5,0,1,1,4,1,2,1,6,4,0,6,8,3,2,3,7,10,1,1,1,3,
  3,13,0,14,0,9,1,2,3,13,0,14,0,5,1,1,1,15,1,14,1,10,4,1,
  16,17,18,2,9,11,12,1,4,7,10,1,0,0,10,1,3,3,5,3,6,3,11,10,
  0,0,9,1,2,3,19,20,21,0,9,1,0,3,11,10,0,0,4,1,22,21,11,2,
  15,16,4,1,23,22,11,2,14,17,4,1,14,23,11,2,13,18,5,1,1,1,14,1,
  11,1,19,10,1,1,1,3,3,10,0,11,0,9,1,2,3,10,0,11,0,5,1,1,
  1,24,1,11,1,22,4,1,12,25,26,2,21,23,3,1,12,26,1,24,0,1,1,0,
  4,1,26,12,3,2,25,26,4,1,18,26,3,2,20,27,4,1,16,18,3,2,12,28,
  17,0,2,27,2,2,8,29,14,2,0,3,1,30,31,2,4
]

theorem literalAccepted : tokenCheckFor protocolTokens ⟨[],protocolClaim protocol⟩=true := by decide

theorem actualProtocolDerives : Derives plain [] (protocolClaim protocol) :=
  tokenCheckForSound _ _ literalAccepted

#print axioms actualProtocolDerives
#eval encodePacked table == protocolTokens
end Aperture.PRA.Object.Certificates.Compact.ProtocolFixture
