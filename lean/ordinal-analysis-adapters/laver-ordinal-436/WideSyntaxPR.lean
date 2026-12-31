import ClockSyntaxPR
namespace Aperture.ComputabilityBridge
open Bridge Code
open SyntaxPR
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] SyntaxPR
attribute [local irreducible] Code.left Code.right Code.neg Code.consCode Code.hd Code.tl Code.advance Code.revStep Code.revMap Code.mapCode Aperture.Code.nth Aperture.Code.entry Aperture.Graded.Code.liftCode Aperture.Graded.Code.gapCode Aperture.Graded.Code.getCode Aperture.Graded.Code.shiftSummary Aperture.Graded.Code.make Aperture.Graded.Code.makeGuard Aperture.Graded.Code.protect Aperture.Graded.Code.prepend Aperture.Graded.Code.moveSlot Aperture.Graded.Code.movePool Aperture.Graded.Code.ret Aperture.Graded.Code.push Aperture.Graded.Code.tag Aperture.Graded.Code.args Aperture.Graded.Code.readPool Aperture.Graded.Code.buildCode Aperture.Graded.Code.guardedCall Aperture.Graded.Code.closureCall Aperture.Graded.Code.arrowCall Aperture.Graded.Code.signal Aperture.Graded.Code.callCode Aperture.Graded.Code.openingCode Aperture.Graded.Code.observeCode Aperture.Graded.Code.shiftLink Aperture.Graded.Code.pin Aperture.Graded.Code.send Aperture.Graded.Code.keepPayload Aperture.Graded.Code.receive Aperture.Graded.Code.hitCode Aperture.Graded.Code.wireCode Aperture.Graded.Code.launchCode Aperture.Graded.Code.continueCode Aperture.Graded.Code.transportCode Aperture.Graded.Code.openCode Aperture.Graded.Code.loopCode Aperture.Graded.Code.askCode Aperture.Graded.Code.dispatch Aperture.Graded.Code.machine Aperture.Graded.Code.transitionCode Aperture.Graded.Code.legalCode Aperture.Graded.Code.program Code.one Code.two Code.inc Code.add Code.sub Code.pair Code.chooseZero Code.eqIf Code.ltIf Code.iterate Code.constant Aperture.Graded.Wide.protect Aperture.Graded.Wide.slot Aperture.Graded.Wide.movePool Aperture.Graded.Wide.buildCode Aperture.Graded.Wide.arrowCall Aperture.Graded.Wide.callCode Aperture.Graded.Wide.openingCode Aperture.Graded.Wide.observeCode Aperture.Graded.Wide.send Aperture.Graded.Wide.keepPayload Aperture.Graded.Wide.receive Aperture.Graded.Wide.hitCode Aperture.Graded.Wide.wireCode Aperture.Graded.Wide.launchCode Aperture.Graded.Wide.continueCode Aperture.Graded.Wide.openCode Aperture.Graded.Wide.loopCode Aperture.Graded.Wide.askCode Aperture.Graded.Wide.dispatch Aperture.Graded.Wide.machine Aperture.Graded.Wide.carry Aperture.Graded.Wide.kernel Aperture.Graded.Wide.accept Aperture.Graded.Wide.legalCode Aperture.Graded.Wide.program

theorem wide_protect {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Wide.protect (x0 a) (x1 a) := by
  unfold Aperture.Graded.Wide.protect
  try dsimp only
  deriveClockSyntax

theorem wide_slot {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Wide.slot (x0 a) (x1 a) := by
  unfold Aperture.Graded.Wide.slot
  try dsimp only
  deriveClockSyntax

theorem wide_movePool {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Wide.movePool (x0 a) (x1 a) := by
  unfold Aperture.Graded.Wide.movePool
  try dsimp only
  deriveClockSyntax

theorem wide_buildCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Wide.buildCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Wide.buildCode
  try dsimp only
  deriveClockSyntax

theorem wide_arrowCall {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.arrowCall (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.arrowCall
  try dsimp only
  deriveClockSyntax

theorem wide_callCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.callCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.callCode
  try dsimp only
  deriveClockSyntax

theorem wide_openingCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Wide.openingCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Wide.openingCode
  try dsimp only
  deriveClockSyntax

theorem wide_observeCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Wide.observeCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Wide.observeCode
  try dsimp only
  deriveClockSyntax

theorem wide_send {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Wide.send (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Wide.send
  try dsimp only
  deriveClockSyntax

theorem wide_keepPayload {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Wide.keepPayload (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Wide.keepPayload
  try dsimp only
  deriveClockSyntax

theorem wide_receive {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Wide.receive (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Wide.receive
  try dsimp only
  deriveClockSyntax

theorem wide_hitCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Wide.hitCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Wide.hitCode
  try dsimp only
  deriveClockSyntax

theorem wide_wireCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (x6 : A→E) (x7 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) (h6 : SyntaxPR x6) (h7 : SyntaxPR x7) :
    SyntaxPR fun a=>Aperture.Graded.Wide.wireCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a) (x7 a) := by
  unfold Aperture.Graded.Wide.wireCode
  try dsimp only
  deriveClockSyntax

theorem wide_launchCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.launchCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.launchCode
  try dsimp only
  deriveClockSyntax

theorem wide_continueCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.continueCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.continueCode
  try dsimp only
  deriveClockSyntax

theorem wide_openCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Wide.openCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Wide.openCode
  try dsimp only
  deriveClockSyntax

theorem wide_loopCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.loopCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.loopCode
  try dsimp only
  deriveClockSyntax

theorem wide_askCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Wide.askCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Wide.askCode
  try dsimp only
  deriveClockSyntax

theorem wide_dispatch {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Wide.dispatch (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Wide.dispatch
  try dsimp only
  deriveClockSyntax

theorem wide_machine {A : Type} [Primcodable A] (x0 : A→Nat) (h0 : Primrec x0) :
    SyntaxPR fun a=>Aperture.Graded.Wide.machine (x0 a) := by
  unfold Aperture.Graded.Wide.machine
  try dsimp only
  deriveClockSyntax

theorem wide_carry {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Wide.carry (x0 a) (x1 a) := by
  unfold Aperture.Graded.Wide.carry
  try dsimp only
  deriveClockSyntax

theorem wide_kernel {A : Type} [Primcodable A] (x0 : A→Nat) (h0 : Primrec x0) :
    SyntaxPR fun a=>Aperture.Graded.Wide.kernel (x0 a) := by
  unfold Aperture.Graded.Wide.kernel
  try dsimp only
  deriveClockSyntax

theorem wide_accept {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Wide.accept (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Wide.accept
  try dsimp only
  deriveClockSyntax

theorem wide_legalCode {A : Type} [Primcodable A] (x0 : A→Nat) (h0 : Primrec x0) :
    SyntaxPR fun a=>Aperture.Graded.Wide.legalCode (x0 a) := by
  unfold Aperture.Graded.Wide.legalCode
  try dsimp only
  deriveClockSyntax

theorem wide_program {A : Type} [Primcodable A] (x0 : A→Nat) (h0 : Primrec x0) :
    SyntaxPR fun a=>Aperture.Graded.Wide.program (x0 a) := by
  unfold Aperture.Graded.Wide.program
  try dsimp only
  deriveClockSyntax

#print axioms wide_program
end Aperture.ComputabilityBridge
