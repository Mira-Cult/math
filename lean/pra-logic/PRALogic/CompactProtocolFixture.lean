import PRALogic.CompactBuilder
import PRALogic.ProofAutomation
import PRALogic.CompactProofCodec

/-! Actual constructive instance of the original protocol recipe.
Input checker accepts x=1; initial certificate is zero; update
preserves the prior certificate; the validity program takes its
successor. The emitted object proof uses the real PR recursion,
composition, projection, congruence, hypothesis and induction rules. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact.ProtocolFixture
open Aperture.PRA Aperture.PRA.Object.Automation Aperture.Code Aperture.Bridge

def protocol : Protocol :=
  ⟨.proj 0,.zero,one .succ (.proj 2),.proj 2⟩

def ctorArgs (n x c : Tm) : Fin 3→Tm := push n (push x (push c Fin.elim0))
def stepArgs : Fin 3→PR 3 := push (.proj 1) (push (.proj 2) (push (.proj 0) Fin.elim0))
def recStep : PR 3 := .comp protocol.update stepArgs

def cert (n x : Tm) : Tm := .two protocol.cert n x
def valid (n x : Tm) : Tm := .three protocol.valid n x (cert n x)

def eqSucc (Γ : List Fm) (t u : Tm) (proof : Nat) : Builder Nat :=
  emitRow (.cong Γ .succ (push t Fin.elim0) (push u Fin.elim0)) [proof]

/-- Actual unfolding of the validity graph to the successor of its
certificate, by real composition and projection rule nodes. -/
def validRead (Γ : List Fm) (n x c : Tm) : Builder Nat := do
  let v:=ctorArgs n x c
  let args : Fin 1→PR 3:=fun _=>.proj 2
  let a:=Tm.op (.proj 2 : PR 3) v
  let b:=Tm.op .succ (fun _=>a)
  let p←emitRow (.comp Γ .succ args v) []
  let q←emitRow (.proj Γ (2:Fin 3) v) []
  let r←eqSucc Γ a c q
  emitRow (.trans Γ (.op protocol.valid v) b c.succ) [p,r]

def baseCert (Γ : List Fm) (x : Tm) : Builder Nat := do
  let v:=push x Fin.elim0
  let p←emitRow (.recZ Γ protocol.initial recStep v) []
  let q←emitRow (.zero Γ v) []
  emitRow (.trans Γ (cert .zero x) (.op protocol.initial v) .zero) [p,q]

def stepCert (Γ : List Fm) (i x : Tm) : Builder Nat := do
  let v:=push x Fin.elim0
  let old:=cert i x
  let recArgs:=push old (push i v)
  let ys:=fun j=>Tm.op (stepArgs j) recArgs
  let p←emitRow (.recS Γ protocol.initial recStep i v) []
  let q←emitRow (.comp Γ protocol.update stepArgs recArgs) []
  let r←emitRow (.proj Γ (2:Fin 3) ys) []
  let s←emitRow (.proj Γ (0:Fin 3) recArgs) []
  let a←emitRow (.trans Γ (Tm.op protocol.update ys) (Tm.op (.proj 0:PR 3) recArgs) old) [r,s]
  let b←emitRow (.trans Γ (Tm.op recStep recArgs) (Tm.op protocol.update ys) old) [q,a]
  emitRow (.trans Γ (cert i.succ x) (Tm.op recStep recArgs) old) [p,b]

def base (Γ : List Fm) (x : Tm) : Builder Nat := do
  let a←validRead Γ .zero x (cert .zero x)
  let b←baseCert Γ x
  let c←eqSucc Γ (cert .zero x) .zero b
  emitRow (.trans Γ (valid .zero x) (cert .zero x).succ Tm.zero.succ) [a,c]

def step (Γ : List Fm) (i x : Tm) : Builder Nat := do
  let old:=cert i x
  let new:=cert i.succ x
  let a←validRead Γ i.succ x new
  let b←stepCert Γ i x
  let c←eqSucc Γ new old b
  let d←validRead Γ i x old
  let e←emitRow (.symm Γ (valid i x) old.succ) [d]
  let h←emitRow (.hyp Γ (.eq (valid i x) Tm.zero.succ)) []
  let f←emitRow (.trans Γ old.succ (valid i x) Tm.zero.succ) [e,h]
  let g←emitRow (.trans Γ new.succ old.succ Tm.zero.succ) [c,f]
  emitRow (.trans Γ (valid i.succ x) new.succ Tm.zero.succ) [a,g]

def recipe : Builder Nat := do
  let Γ:=[protocolInput protocol]
  let inv:=protocolMatrix protocol
  let k:=cut Γ inv
  let a←base Γ (.var 0)
  let b←step (inv.plug (.var k)::Γ) (.var k) (.var 0)
  let c←emitRow (.induction Γ inv (.var 1) k) [a,b]
  emitRow (.impI [] (protocolInput protocol) (inv.plug (.var 1))) [c]

def table : PackedTable := produce recipe ⟨[],protocolClaim protocol⟩
def checked : Option (CheckedPacked ⟨[],protocolClaim protocol⟩) :=
  compileBuilder recipe ⟨[],protocolClaim protocol⟩

#eval (table.rows.length,(encodePacked table).length,(text table).utf8ByteSize)
#eval (table.check,checked.isSome)
end Aperture.PRA.Object.Certificates.Compact.ProtocolFixture
