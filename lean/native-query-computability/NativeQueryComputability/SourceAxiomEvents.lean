import NativeQueryComputability.SourceStabilityEvents
import GradedClocks.Internal.ApertureTierAxioms
import GradedClocks.Internal.ApertureTierArithmetic

/-! The original logical initial sequents and arithmetic axiom
templates. Proof witnesses are erased only after retaining the
source typing constructors as finite events. -/
namespace NativeQuery.SourceAxiomEvents
open Z3Source Aperture.Tier.Source
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open Aperture.Pure.Oracle (E)
local infixr:67 " +: " => Frame.push

def offerE (a : Ty) (k : Nat) (es : Events) := bindE a G es (callE (k+1) 0)
theorem offerExact {c : Ctx} {a : Fm} {u : E}
    (ht : ∀ Γ,Tame.Check (grade c) Γ u (ty a)) (hs) (Δ : Frame c) (l : Ls Δ []) (k : Rs Δ [a]) :
    emitProof (offer c a u ht hs) Δ l k=offerE (ty a) k.top (events (ht Δ.types).typing) := rfl

def yesE : Events := lamE (fn G G) G (bindE G G [event 2] (callE 1 0))

def axiomE : PAAxiom→Events
  | .succNeZero => lamE G (fn (jt G) G) (lamE (jt G) G (bindE (fn G G) G (lamE G G (retE G 0)) (callE 1 0)))
  | .succInj => lamE G (fn G (fn (jt G) (jt G))) (lamE G (fn (jt G) (jt G)) (lamE (jt G) (jt G) (retE (jt G) 0)))
  | .addZero | .mulZero => lamE G (jt G) yesE
  | .addSucc | .mulSucc => lamE G (fn G (jt G)) (lamE G (jt G) yesE)

theorem axiomTypedExact (r : Nat) (ax : PAAxiom) (Γ : List Ty) :
    events (axiomTyped (r:=r) ax Γ).typing=axiomE ax := by cases ax <;> rfl

def inductionE (a : Ty) : Events :=
  lamE a (fn (fn G (fn a a)) (fn G a))
    (lamE (fn G (fn a a)) (fn G a) (lamE G a [event 6 (direct a) none 2 1 0]))
theorem inductionTypedExact (r : Nat) (a : Fm) (Γ : List Ty) :
    events (inductionTyped (r:=r) a Γ).typing=inductionE (ty a) := by
  unfold inductionTyped
  erw [eventsTameMprOf _ _ (by simp [indFormula,ty,Num.tySub,Num.tyNext,universalT] :
    ty (indFormula a)=fn (ty a) (fn (fn G (fn (ty a) (ty a))) (fn G (ty a))))]
  rfl

theorem numericTransportExact (c : Ctx) (x y : NumTm) (a : Fm)
    (Δ : Frame c) (l : Ls Δ [.eqN x y,a.subst .nat 0 (.num x)]) (k : Rs Δ [a.subst .nat 0 (.num y)]) :
    emitProof (moveN c x y a) Δ l k=bindE (fn G G) G
      (lamE G G (callE (k.top+1) (l.tail.top+1))) (callE (l.top+1) 0) := rfl

def twinsE (a : Ty) := bindE (fn a a) (biT a a) (lamE a a (retE a 0)) (pairE (fn a a) (fn a a) 0 0)
theorem twinsExact (r : Nat) (a : Ty) (Γ : List Ty) :
    events (twinsTyped (r:=r) a Γ).typing=twinsE a := rfl

def equalXE (i : Nat) := lamE G (biT (.var i) (.var i)) (twinsE (.var i))
def equalFE (j i : Nat) := let a:=point j i 0
    genE j (methods j 0 (biT a a)) (lamE (stT j 0) (fn (gdT j 0) (biT a a)) (lamE (gdT j 0) (biT a a) (twinsE a)))

theorem equalNExact (c : Ctx) (t : NumTm) (Δ : Frame c) (l : Ls Δ []) (k : Rs Δ [.eqN t t]) :
    emitProof (equalN c t) Δ l k=offerE (jt G) k.top yesE := rfl
theorem equalXExact (c : Ctx) (i : Nat) (Δ : Frame c) (l : Ls Δ []) (k : Rs Δ [equation .nat i i]) :
    emitProof (equalX c i) Δ l k=offerE (eqT 0 i i) k.top (equalXE i) := rfl
theorem equalFExact (c : Ctx) (t : SortTy) (i : Nat) (Δ : Frame c) (l : Ls Δ []) (k : Rs Δ [equation (.set t) i i]) :
    emitProof (equalF c t i) Δ l k=offerE (eqT (t.level+1) i i) k.top (equalFE t.level i) := by
  simp only [emitProof,equalF,offer,events,Tame.Check.bind,offerE,bindE,Tame.Check.call,callE,equalFE]
  erw [eventsTameMprOf _ _ (equationTy (.set t) i i)]
  rw [equationTy]
  rfl

def extE (j : Nat) : Events :=
  let a:=eqT j 1 0; let b:=fn a a
  let ib:=allT j b
  genE j (methods j 0 ib) (lamE (stT j 0) (fn (gdT j 0) ib)
    (lamE (gdT j 0) ib (genE j (methods j 0 b) (lamE (stT j 0) (fn (gdT j 0) b)
      (lamE (gdT j 0) b (lamE a a (retE a 0)))))))


theorem extExact (c : Ctx) (t : SortTy) (ok : c.allows (.set t)=true) (Δ : Frame c) (l : Ls Δ []) (k : Rs Δ [extFormula t]) :
    emitProof (ext c t ok) Δ l k=offerE (ty (extFormula t)) k.top (extE t.level) := by
  simp only [emitProof,ext,offer,events,Tame.Check.bind,offerE,bindE,Tame.Check.call,callE]
  erw [eventsTameMprOf _ _ (congrArg (fun v=>allT t.level (allT t.level (fn v (ty (equation t 1 0))))) (extTy t))]
  simp [Tame.Check.gen,Tame.Check.lam,Tame.Check.ret,events,extE,genE,lamE,retE,equationTy,Signature.bind]

#print axioms extExact
#print axioms inductionTypedExact
#print axioms axiomTypedExact
#print axioms numericTransportExact
#print axioms equalFExact
end NativeQuery.SourceAxiomEvents
