import NativeQueryComputability.ClockSyntaxTactic
import GradedClocks.Internal.ApertureWideLiteral

namespace Aperture.ComputabilityBridge
open Bridge Code
open SyntaxPR
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 5000
attribute [local irreducible] SyntaxPR
attribute [local irreducible] Code.left Code.right Code.neg Code.consCode Code.hd Code.tl Code.advance Code.revStep Code.revMap Code.mapCode Aperture.Code.nth Aperture.Code.entry Aperture.Graded.Code.liftCode Aperture.Graded.Code.gapCode Aperture.Graded.Code.getCode Aperture.Graded.Code.shiftSummary Aperture.Graded.Code.make Aperture.Graded.Code.makeGuard Aperture.Graded.Code.protect Aperture.Graded.Code.prepend Aperture.Graded.Code.moveSlot Aperture.Graded.Code.movePool Aperture.Graded.Code.ret Aperture.Graded.Code.push Aperture.Graded.Code.tag Aperture.Graded.Code.args Aperture.Graded.Code.readPool Aperture.Graded.Code.buildCode Aperture.Graded.Code.guardedCall Aperture.Graded.Code.closureCall Aperture.Graded.Code.arrowCall Aperture.Graded.Code.signal Aperture.Graded.Code.callCode Aperture.Graded.Code.openingCode Aperture.Graded.Code.observeCode Aperture.Graded.Code.shiftLink Aperture.Graded.Code.pin Aperture.Graded.Code.send Aperture.Graded.Code.keepPayload Aperture.Graded.Code.receive Aperture.Graded.Code.hitCode Aperture.Graded.Code.wireCode Aperture.Graded.Code.launchCode Aperture.Graded.Code.continueCode Aperture.Graded.Code.transportCode Aperture.Graded.Code.openCode Aperture.Graded.Code.loopCode Aperture.Graded.Code.askCode Aperture.Graded.Code.dispatch Aperture.Graded.Code.machine Aperture.Graded.Code.transitionCode Aperture.Graded.Code.legalCode Aperture.Graded.Code.program Code.one Code.two Code.inc Code.add Code.sub Code.pair Code.chooseZero Code.eqIf Code.ltIf Code.iterate Code.constant

theorem syntaxLeft {A : Type} [Primcodable A] (f : A→E) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.left (f a) := by unfold Code.left; deriveClockSyntax
theorem syntaxRight {A : Type} [Primcodable A] (f : A→E) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.right (f a) := by unfold Code.right; deriveClockSyntax
theorem syntaxNeg {A : Type} [Primcodable A] (f : A→E) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.neg (f a) := by unfold Code.neg; deriveClockSyntax
theorem syntaxCons {A : Type} [Primcodable A] (f g : A→E) (h : SyntaxPR f) (k : SyntaxPR g) :
    SyntaxPR fun a=>Code.consCode (f a) (g a) := by unfold Code.consCode; deriveClockSyntax
theorem syntaxHd {A : Type} [Primcodable A] (f : A→E) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.hd (f a) := by unfold Code.hd; deriveClockSyntax
theorem syntaxTl {A : Type} [Primcodable A] (f : A→E) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.tl (f a) := by unfold Code.tl; deriveClockSyntax

theorem syntaxAdvance {A : Type} [Primcodable A] (f : A→PR 2) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.advance (f a) := by
  unfold Code.advance
  try dsimp only
  deriveClockSyntax

theorem syntaxRevStep {A : Type} [Primcodable A] (f : A→PR 1) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.revStep (f a) := by unfold Code.revStep; dsimp only; deriveClockSyntax
theorem syntaxRevMap {A : Type} [Primcodable A] (f : A→PR 1) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.revMap (f a) := by
  unfold Code.revMap
  apply SyntaxPR.one (SyntaxPR.const _)
  apply SyntaxPR.two (SyntaxPR.iterate (syntaxRevStep f h)) <;> apply SyntaxPR.const
theorem syntaxMap {A : Type} [Primcodable A] (f : A→PR 1) (h : SyntaxPR f) :
    SyntaxPR fun a=>Code.mapCode (f a) := by
  unfold Code.mapCode
  apply SyntaxPR.two (SyntaxPR.const _) (SyntaxPR.const _)
  exact SyntaxPR.two (syntaxRevMap f h) (SyntaxPR.const _) (SyntaxPR.const _)

theorem syn_nth {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Code.nth (x0 a) (x1 a) := by
  unfold Aperture.Code.nth
  try dsimp only
  deriveClockSyntax

theorem syn_entry {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Code.entry (x0 a) (x1 a) := by
  unfold Aperture.Code.entry
  try dsimp only
  deriveClockSyntax

theorem syn_liftCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.liftCode (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.liftCode
  try dsimp only
  deriveClockSyntax

theorem syn_gapCode {A : Type} [Primcodable A] (x0 : A→E) (h0 : SyntaxPR x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.gapCode (x0 a) := by
  unfold Aperture.Graded.Code.gapCode
  try dsimp only
  deriveClockSyntax

theorem syn_getCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.getCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.getCode
  try dsimp only
  deriveClockSyntax

theorem syn_shiftSummary {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.shiftSummary (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.shiftSummary
  try dsimp only
  deriveClockSyntax

theorem syn_make {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.make (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.make
  try dsimp only
  deriveClockSyntax

theorem syn_makeGuard {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.makeGuard (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.makeGuard
  try dsimp only
  deriveClockSyntax

theorem syn_protect {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.protect (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.protect
  try dsimp only
  deriveClockSyntax

theorem syn_prepend {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.prepend (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.prepend
  try dsimp only
  deriveClockSyntax

theorem syn_moveSlot {A : Type} [Primcodable A] (x0 : A→Nat) (h0 : Primrec x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.moveSlot (x0 a) := by
  unfold Aperture.Graded.Code.moveSlot
  try dsimp only
  deriveClockSyntax

theorem syn_movePool {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.movePool (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.movePool
  try dsimp only
  deriveClockSyntax

theorem syn_ret {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.ret (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.ret
  try dsimp only
  deriveClockSyntax

theorem syn_push {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.push (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.push
  try dsimp only
  deriveClockSyntax

theorem syn_tag {A : Type} [Primcodable A] (x0 : A→E) (h0 : SyntaxPR x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.tag (x0 a) := by
  unfold Aperture.Graded.Code.tag
  try dsimp only
  deriveClockSyntax

theorem syn_args {A : Type} [Primcodable A] (x0 : A→E) (h0 : SyntaxPR x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.args (x0 a) := by
  unfold Aperture.Graded.Code.args
  try dsimp only
  deriveClockSyntax

theorem syn_readPool {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.readPool (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.readPool
  try dsimp only
  deriveClockSyntax

theorem syn_buildCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Code.buildCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Code.buildCode
  try dsimp only
  deriveClockSyntax

theorem syn_guardedCall {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.guardedCall (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.guardedCall
  try dsimp only
  deriveClockSyntax

theorem syn_closureCall {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.closureCall (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.closureCall
  try dsimp only
  deriveClockSyntax

theorem syn_arrowCall {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.arrowCall (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.arrowCall
  try dsimp only
  deriveClockSyntax

theorem syn_signal {A : Type} [Primcodable A] (x0 : A→E) (h0 : SyntaxPR x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.signal (x0 a) := by
  unfold Aperture.Graded.Code.signal
  try dsimp only
  deriveClockSyntax

theorem syn_callCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.callCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.callCode
  try dsimp only
  deriveClockSyntax

theorem syn_openingCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.openingCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.openingCode
  try dsimp only
  deriveClockSyntax

theorem syn_observeCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.observeCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.observeCode
  try dsimp only
  deriveClockSyntax

theorem syn_shiftLink {A : Type} [Primcodable A] (x0 : A→E) (h0 : SyntaxPR x0) :
    SyntaxPR fun a=>Aperture.Graded.Code.shiftLink (x0 a) := by
  unfold Aperture.Graded.Code.shiftLink
  try dsimp only
  deriveClockSyntax

theorem syn_pin {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.pin (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.pin
  try dsimp only
  deriveClockSyntax

theorem syn_send {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Code.send (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Code.send
  try dsimp only
  deriveClockSyntax

theorem syn_keepPayload {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Code.keepPayload (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Code.keepPayload
  try dsimp only
  deriveClockSyntax

theorem syn_receive {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) :
    SyntaxPR fun a=>Aperture.Graded.Code.receive (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) := by
  unfold Aperture.Graded.Code.receive
  try dsimp only
  deriveClockSyntax

theorem syn_hitCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Code.hitCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Code.hitCode
  try dsimp only
  deriveClockSyntax

theorem syn_wireCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (x6 : A→E) (x7 : A→E) (h0 : Primrec x0) (h1 : Primrec x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) (h6 : SyntaxPR x6) (h7 : SyntaxPR x7) :
    SyntaxPR fun a=>Aperture.Graded.Code.wireCode (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a) (x7 a) := by
  unfold Aperture.Graded.Code.wireCode
  try dsimp only
  deriveClockSyntax

theorem syn_launchCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.launchCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.launchCode
  try dsimp only
  deriveClockSyntax

theorem syn_continueCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.continueCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.continueCode
  try dsimp only
  deriveClockSyntax

theorem syn_transportCode {A : Type} [Primcodable A] (x0 : A→E) (x1 : A→E) (x2 : A→E) (h0 : SyntaxPR x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.transportCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.transportCode
  try dsimp only
  deriveClockSyntax

theorem syn_openCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) :
    SyntaxPR fun a=>Aperture.Graded.Code.openCode (x0 a) (x1 a) (x2 a) := by
  unfold Aperture.Graded.Code.openCode
  try dsimp only
  deriveClockSyntax

theorem syn_loopCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.loopCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.loopCode
  try dsimp only
  deriveClockSyntax

theorem syn_askCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→E) (x2 : A→E) (x3 : A→E) (h0 : Primrec x0) (h1 : SyntaxPR x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) :
    SyntaxPR fun a=>Aperture.Graded.Code.askCode (x0 a) (x1 a) (x2 a) (x3 a) := by
  unfold Aperture.Graded.Code.askCode
  try dsimp only
  deriveClockSyntax

theorem syn_dispatch {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (x2 : A→E) (x3 : A→E) (x4 : A→E) (x5 : A→E) (h0 : Primrec x0) (h1 : Primrec x1) (h2 : SyntaxPR x2) (h3 : SyntaxPR x3) (h4 : SyntaxPR x4) (h5 : SyntaxPR x5) :
    SyntaxPR fun a=>Aperture.Graded.Code.dispatch (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) := by
  unfold Aperture.Graded.Code.dispatch
  try dsimp only
  deriveClockSyntax

theorem syn_machine {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (h0 : Primrec x0) (h1 : Primrec x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.machine (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.machine
  try dsimp only
  deriveClockSyntax

theorem syn_transitionCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (h0 : Primrec x0) (h1 : Primrec x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.transitionCode (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.transitionCode
  try dsimp only
  deriveClockSyntax

theorem syn_legalCode {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (h0 : Primrec x0) (h1 : Primrec x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.legalCode (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.legalCode
  try dsimp only
  deriveClockSyntax

theorem syn_program {A : Type} [Primcodable A] (x0 : A→Nat) (x1 : A→Nat) (h0 : Primrec x0) (h1 : Primrec x1) :
    SyntaxPR fun a=>Aperture.Graded.Code.program (x0 a) (x1 a) := by
  unfold Aperture.Graded.Code.program
  try dsimp only
  deriveClockSyntax

#print axioms syn_program
end Aperture.ComputabilityBridge
