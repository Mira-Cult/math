import PRALogic.CompactBuilder

/-! Derived logical rule builders for the actual implication/bottom PRA
certificate calculus. Each returned handle is checked by the same local
rule checker as all existing proof-table rows; no new rule is trusted. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact

def useImp (g : List Fm) (p q : Fm) (imp arg : Nat) : Builder Nat :=
  emitRow (.impE g p q) [imp,arg]

def weakenHandle (g d : List Fm) (p : Fm) (row : Nat) : Builder Nat :=
  emitRow (.weaken g d p) [row]

def andIntroHandle (g : List Fm) (p q : Fm) (left right : Nat) : Builder Nat := do
  let h := .imp p q.neg
  let d := h::g
  let a ← weakenHandle g d p left
  let b ← weakenHandle g d q right
  let c ← emitRow (.hyp d h) []
  let n ← useImp d p q.neg c a
  let f ← useImp d q .bot n b
  emitRow (.impI g h .bot) [f]

def andLeftHandle (g : List Fm) (p q : Fm) (row : Nat) : Builder Nat := do
  let d := p.neg::g
  let e := p::d
  let c ← weakenHandle g d (p.conj q) row
  let a ← emitRow (.hyp e p) []
  let n ← emitRow (.hyp e p.neg) []
  let f ← useImp e p .bot n a
  let t ← emitRow (.falseE e q.neg) [f]
  let u ← emitRow (.impI d p q.neg) [t]
  let v ← useImp d (.imp p q.neg) .bot c u
  emitRow (.classical g p) [v]

def andRightHandle (g : List Fm) (p q : Fm) (row : Nat) : Builder Nat := do
  let d := q.neg::g
  let e := p::d
  let c ← weakenHandle g d (p.conj q) row
  let n ← emitRow (.hyp e q.neg) []
  let u ← emitRow (.impI d p q.neg) [n]
  let v ← useImp d (.imp p q.neg) .bot c u
  emitRow (.classical g q) [v]

def orLeftHandle (g : List Fm) (p q : Fm) (row : Nat) : Builder Nat := do
  let d:=p.neg::g
  let a←weakenHandle g d p row
  let n←emitRow (.hyp d p.neg) []
  let f←useImp d p .bot n a
  let b←emitRow (.falseE d q) [f]
  emitRow (.impI g p.neg q) [b]

def orRightHandle (g : List Fm) (p q : Fm) (row : Nat) : Builder Nat := do
  let d:=p.neg::g
  let b←weakenHandle g d q row
  emitRow (.impI g p.neg q) [b]

/-- Branch handles respectively prove r from p::g and q::g, rather than
being host-language continuations or unchecked semantic proofs. -/
def orElimHandle (g : List Fm) (p q r : Fm)
    (major left right : Nat) : Builder Nat := do
  let d:=r.neg::g
  let e:=p::d
  let l←weakenHandle (p::g) e r left
  let nr←emitRow (.hyp e r.neg) []
  let bad←useImp e r .bot nr l
  let np←emitRow (.impI d p .bot) [bad]
  let m←weakenHandle g d (p.disj q) major
  let b←useImp d p.neg q m np
  let qr←weakenHandle (q::g) (q::d) r right
  let qr'←emitRow (.impI d q r) [qr]
  let rr←useImp d q r qr' b
  let n←emitRow (.hyp d r.neg) []
  let f←useImp d r .bot n rr
  emitRow (.classical g r) [f]

end Aperture.PRA.Object.Certificates.Compact
