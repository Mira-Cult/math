import SourceProofTransport.Lazy.StockLazyUnifiedFront
import SourceProofTransport.Calculus.GentzenGeneratedClosureCommuting
import GradedClocks.Internal.ApertureTierPair

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
abbrev HCode := Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher.Code
abbrev Pgm := Aperture.Pure.Oracle.E
abbrev Role := StockIndexedCutTree.Role
abbrev Form := RichGentzen.E
abbrev N (a : Ty) := Ty.arr a .ground
abbrev P (a : Ty) := Ty.arr (N a) .ground
abbrev Pair (a b : Ty) := Source.andT (P a) (P b)

def V : Form → Ty
  | .conj a b => Pair (V a) (V b)
  | .neg a => N (V a)
  | _ => .ground

def signedTy : RichGentzen.Signed → Ty
  | .pos a => P (V a)
  | .neg a => N (V a)

def layout (F : Frame) : List Ty := F.map (signedTy ∘ Row.sign)

abbrev Term (G : List Ty) (a : Ty := .ground) := (_e : Pgm) × HCode G _e a
abbrev Body (F : Frame) := Term (layout F)

def Term.rehost {G H : List Ty} {a : Ty} (p : Term G a) (r : Route G H) : Term H a :=
  p.2.transport r

theorem lookup {F : Frame} {s : RichGentzen.Signed} {r : Role} (h : Read F r s) :
    (layout F)[h.slot]? = some (signedTy s) := by
  simp only [layout,List.getElem?_map,h.hit]
  rfl

def routeSlot {F D : Frame} (h : ThinMap F D) : Nat → Nat
  | 0 => match h with | .nil => 0 | .cons q _ => q.slot
  | i+1 => match h with | .nil => 0 | .cons _ t => routeSlot t i
termination_by structural h

def pull {F D : Frame} (h : ThinMap F D) : Route (layout D) (layout F) where
  slot := routeSlot h
  valid := by
    intro i a hit
    induction h generalizing i with
    | nil => simp [layout] at hit
    | cons q t ih =>
      cases i with
      | zero =>
        change some _ = some a at hit
        cases hit
        exact lookup q
      | succ n => exact ih hit

def weaken (Γ : List Ty) (a : Ty) : Route Γ (a::Γ) :=
  ⟨Nat.succ,fun h => h⟩

/-- Saved Class split body reads [left,right] while the curried E
callback reaches [right,left,boxedPair] plus untouched ambient rows. -/
def swapPush (Γ : List Ty) (a b c : Ty) : Route (a::b::Γ) (b::a::c::Γ) where
  slot
    | 0 => 1
    | 1 => 0
    | n+2 => n+3
  valid := by
    intro i t h
    rcases i with _|i
    · exact h
    · rcases i with _|n
      · exact h
      · exact h

def cut {F : Frame} {a : Form} {l r : Role}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,pos a⟩::F)) : Body F :=
  ⟨_,.bind (.lam L.2) R.2⟩

def andR {F : Frame} {a b : Form} {src l r : Role}
    (q : Read F src (neg (.conj a b))) (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F)) :
    Body F :=
  let repl := R.rehost ((weaken (layout F) (P (V a))).push (N (V b)))
  let both : HCode (P (V b)::P (V a)::layout F) (.lam (Source.AndIntro.pairBody 1 0))
      (Pair (V a) (V b)) :=
    .lam (.bind (a:=Ty.arr (P (V b)) .ground) (.call (a:=P (V a)) rfl rfl)
      (.call (a:=P (V b)) rfl rfl))
  ⟨_,.bind (.bind (.lam L.2) (.bind (.lam repl.2) both))
    (.call (i:=q.slot+1) (j:=0) (a:=Pair (V a) (V b)) (lookup q) rfl)⟩

def andL {F : Frame} {a b : Form} {src l r : Role}
    (q : Read F src (pos (.conj a b))) (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)) :
    Body F :=
  let M := K.rehost (swapPush (layout F) (P (V a)) (P (V b)) (Pair (V a) (V b)))
  let openPair : HCode (Pair (V a) (V b)::layout F) (Source.AndIntro.openBoth 0 M.1) .ground :=
    .bind (.lam (.lam M.2)) (.call (a:=Ty.arr (P (V a)) (.arr (P (V b)) .ground)) rfl rfl)
  ⟨_,.bind (.lam openPair) (.call (i:=q.slot+1) (j:=0) (a:=N (Pair (V a) (V b))) (lookup q) rfl)⟩

def aliasNotF {F : Frame} {a : Form} {src r : Role}
    (q : Read F src (neg (.neg a))) : Route (layout (⟨r,pos a⟩::F)) (layout F) where
  slot
    | 0 => q.slot
    | j+1 => j
  valid := by
    intro i t h
    cases i with
    | zero =>
      change some _ = some t at h
      cases h
      exact lookup q
    | succ i => exact h

def notF {F : Frame} {a : Form} {src r : Role}
    (q : Read F src (neg (.neg a))) (K : Body (⟨r,pos a⟩::F)) : Body F :=
  K.rehost (aliasNotF q)

def notT {F : Frame} {a : Form} {src r : Role}
    (q : Read F src (pos (.neg a))) (K : Body (⟨r,neg a⟩::F)) : Body F :=
  let w : HCode (layout F) (.lam (.bind (.lam (.call 0 1)) (.call (q.slot+2) 0))) (N (V a)) :=
    .lam (.bind (.lam (.call (a:=V a) rfl rfl)) (.call (a:=P (V a)) (lookup q) rfl))
  ⟨_,.bind w K.2⟩

def ident {F : Frame} {a : Form} {l r : Role} (p : Read F l (pos a)) (q : Read F r (neg a)) :
    Body F := ⟨_,.call (a:=N (V a)) (lookup p) (lookup q)⟩

def bot {F : Frame} {r : Role} (p : Read F r (pos .bot)) : Body F :=
  ⟨_,.bind (a:=N Ty.ground) (.lam (.ret (i:=0) rfl))
    (.call (i:=p.slot+1) (j:=0) (a:=N Ty.ground) (lookup p) rfl)⟩

#print axioms pull
#print axioms andR
#print axioms andL
#print axioms notT
end Aperture.Tier.RigidLazyCompiler
