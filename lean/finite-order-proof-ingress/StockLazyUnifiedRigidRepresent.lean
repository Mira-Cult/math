
import StockLazyUnifiedRigidBadMacro
import StockLazyUnifiedRigidLiveRoute

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Env)
open StockLazyUnifiedFront (Code nextBad)
open StockArithmeticTerminal (bad badRoof)
open StockReadyMath (Zig)

def idRoute (G : List Ty) : Route G G := ⟨id,fun e => e⟩

def liftPairBody {F : Frame} {G : List Ty} {a b : Form} {l r : Role}
    (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)) (m : Route (layout F) G) :
    Term (P (V b)::P (V a)::Pair (V a) (V b)::G) :=
  K.rehost (routeAfter ((m.push (P (V b))).push (P (V a)))
    (swapPush G (P (V a)) (P (V b)) (Pair (V a) (V b))))

def readyWrap (x : Data) (rho : Aperture.Pure.Oracle.Env) : Data :=
  .clos (.call 0 1) (extend x rho)

def negOutBody (i : Nat) : Pgm :=
  .bind (.lam (.call 0 1)) (.call (i+2) 0)

mutual
/-- This is an actual captured payload relation. Immutable Code/Emits
may be shared; equality of printed formulas never provides a seat.
A right-arm weakening is a physical Route on the same closure body. -/
inductive CellRep {root : Root} {k : Nat} (hk : 1 < k) (C : Frame) :
    {s : RichGentzen.Signed} → Cell (Code root k) k C s → Data → Prop where
  | neutral {a : Form} {owner : Role} (p : Read C owner (neg a)) (base : Aperture.Pure.Oracle.Env) :
      bad a = true → CellRep hk C (.neutral p) (badSeat a base)
  | clos {F : Frame} {a : Form} {r : Role} (L : Code root k (⟨r,neg a⟩::F))
      (g : CEnv root k C F) {G : List Ty} {l : Body (⟨r,neg a⟩::F)} (e : Emits hk L l)
      (m : Route (layout F) G) (rho : Aperture.Pure.Oracle.Env) :
      CaptureRep hk C g m rho →
      CellRep hk C (.clos L g) (.clos (l.rehost (m.push (N (V a)))).1 rho)
  | split {F : Frame} {a b : Form} {l r : Role}
      (K : Code root k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : CEnv root k C F)
      {G : List Ty} {d : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)} (e : Emits hk K d)
      (m : Route (layout F) G) (rho : Aperture.Pure.Oracle.Env) :
      CaptureRep hk C g m rho →
      CellRep hk C (.split K g) (.clos (Source.AndIntro.openBoth 0 (liftPairBody d m).1) rho)
  | pair {a b : Form} {u : Cell (Code root k) k C (pos a)} {v : Cell (Code root k) k C (pos b)}
      (i j : Nat) (frame outside : Aperture.Pure.Oracle.Env) :
      CellRep hk C u (frame i) → CellRep hk C v (frame j) →
      CellRep hk C (.pair u v) (readyWrap (.clos (Source.AndIntro.pairBody i j) frame) outside)
  | negOut {a : Form} {w : Cell (Code root k) k C (pos (.neg a))}
      (i : Nat) (rho : Aperture.Pure.Oracle.Env) :
      CellRep hk C w (rho i) →
      CellRep hk C (.negOut w) (.clos (negOutBody i) rho)
  | posOut {a : Form} {w : Cell (Code root k) k C (neg (.neg a))} {d : Data} :
      CellRep hk C w d → CellRep hk C (.posOut w) d
  | deny {a : Form} {q : Cell (Code root k) k C (neg a)} {d : Data}
      (outside : Aperture.Pure.Oracle.Env) :
      CellRep hk C q d → CellRep hk C (.deny q) (readyWrap d outside)
  | affirm {a : Form} {p : Cell (Code root k) k C (pos a)} {d : Data} :
      CellRep hk C p d → CellRep hk C (.affirm p) d
  | stop (outside : Aperture.Pure.Oracle.Env) :
      CellRep hk C .stop (.clos (.ret 0) outside)
  | castP {a : Form} {p : Cell (Code root k) k C (pos a)} {d : Data} :
      CellRep hk C p d → CellRep hk C (.castP (.nil a) p) d
  | castN {a : Form} {q : Cell (Code root k) k C (neg a)} {d : Data} :
      CellRep hk C q d → CellRep hk C (.castN (.nil a) q) d

inductive CaptureRep {root : Root} {k : Nat} (hk : 1 < k) (C : Frame) :
    {F : Frame} → {G : List Ty} → CEnv root k C F → Route (layout F) G →
    Aperture.Pure.Oracle.Env → Prop where
  | atRoles {F : Frame} {G : List Ty} {g : CEnv root k C F} {m : Route (layout F) G}
      {rho : Aperture.Pure.Oracle.Env} :
      (∀ {r : Role} {s : RichGentzen.Signed} (p : Read F r s),
        CellRep hk C (g.read p) (rho (m.slot p.slot))) → CaptureRep hk C g m rho
end

theorem CaptureRep.atRead {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (o : CaptureRep hk C g m rho) {r s} (p : Read F r s) :
    CellRep hk C (g.read p) (rho (m.slot p.slot)) := by
  cases o with | atRoles h => exact h p

theorem CaptureRep.pulled {root : Root} {k : Nat} {hk : 1 < k} {C F D : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (o : CaptureRep hk C g m rho) (f : ThinMap F D) :
    CaptureRep hk C (g.pull f) (routeAfter (pull f) m) rho :=
  .atRoles (LiveFits.pulled (rel:=CellRep hk C) o.atRead f)

theorem CaptureRep.received {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (o : CaptureRep hk C g m rho) {f : Row} {v : Cell (Code root k) k C f.sign} {x : Data}
    (new : CellRep hk C v x) :
    CaptureRep hk C (.cons v g) (m.push (signedTy f.sign)) (extend x rho) :=
  .atRoles (LiveFits.received (rel:=CellRep hk C) o.atRead new)

theorem CaptureRep.park {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (o : CaptureRep hk C g m rho) (a : Ty) (x : Data) :
    CaptureRep hk C g (routeAfter m (weaken G a)) (extend x rho) := .atRoles o.atRead

theorem captureInvoke {root : Root} {k : Nat} (hk : 1 < k) {C F : Frame} {G : List Ty}
    {a : Form} {r : Role} (L : Code root k (⟨r,neg a⟩::F)) (g : CEnv root k C F)
    (body : Body (⟨r,neg a⟩::F)) (e : Emits hk L body)
    (m : Route (layout F) G) (rho : Aperture.Pure.Oracle.Env) (fit : CaptureRep hk C g m rho)
    (q : Cell (Code root k) k C (neg a)) (x : Data) (arg : CellRep hk C q x) :
    let entered := body.rehost (m.push (N (V a)))
    CellRep hk C (.clos L g) (.clos entered.1 rho) ∧
      Ingress 1 (.invoke (.clos entered.1 rho) x) (.run entered.1 (extend x rho)) ∧
      CaptureRep hk C (.cons (r:=⟨r,neg a⟩) (.castN (.nil a) q) g)
        (m.push (N (V a))) (extend x rho) := by
  exact ⟨.clos L g e m rho fit,callIngress _ _ _,fit.received (.castN arg)⟩


theorem readLiftActual {root : Root} {k : Nat} {C F : Frame} (g : CEnv root k C F)
    (b : Row) {r s} (p : Read F r s) :
    (g.lift b).read p = (g.read p).lift b := by
  cases g with
  | nil => have none := p.hit; simp at none
  | cons x rest =>
    rcases p with ⟨j,hit⟩
    cases j with
    | zero =>
      have e := Option.some.inj hit
      cases e
      rfl
    | succ j => exact readLiftActual rest b ⟨j,hit⟩
termination_by structural g

mutual
theorem CellRep.liftAmbient {root : Root} {k : Nat} {hk : 1 < k} {C : Frame}
    {s : RichGentzen.Signed} {p : Cell (Code root k) k C s} {d : Data}
    (x : CellRep hk C p d) (b : Row) : CellRep hk (b::C) (p.lift b) d :=
  match x with
  | .neutral q env old => .neutral (StockReadyMath.liftRead q b) env old
  | .clos l g e m rho own => .clos l (g.lift b) e m rho (own.liftAmbient b)
  | .split l g e m rho own => .split l (g.lift b) e m rho (own.liftAmbient b)
  | .pair i j rho outside l r => .pair i j rho outside (l.liftAmbient b) (r.liftAmbient b)
  | .negOut i rho w => .negOut i rho (w.liftAmbient b)
  | .posOut w => .posOut (w.liftAmbient b)
  | .deny outside q => .deny outside (q.liftAmbient b)
  | .affirm p => .affirm (p.liftAmbient b)
  | .stop outside => .stop outside
  | .castP p => .castP (p.liftAmbient b)
  | .castN q => .castN (q.liftAmbient b)
termination_by structural x

theorem CaptureRep.liftAmbient {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (t : CaptureRep hk C g m rho) (b : Row) : CaptureRep hk (b::C) (g.lift b) m rho :=
  match t with
  | .atRoles reads => .atRoles (fun p => (readLiftActual g b p).symm ▸ (reads p).liftAmbient b)
termination_by structural t
end

theorem seedReadActual {root : Root} {k : Nat} {C : Frame} {r s} (p : Read C r s) :
    (Env.seed (Code:=Code root k) C).read p = (.neutral p : Cell (Code root k) k C s) := by
  induction C with
  | nil => have no := p.hit; simp at no
  | cons row rest ih =>
    rcases p with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,s⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i =>
      change ((Env.seed (Code:=Code root k) rest).lift row).read (⟨i,hit⟩ : Read rest r s) = _
      rw [readLiftActual,ih]
      rfl

theorem sourceSeedCapture {root : Root} {k : Nat} (hk : 1 < k) (F : Frame)
    (ok : badRoof (bracket F) = true) (tail : Aperture.Pure.Oracle.Env) :
    CaptureRep (root:=root) hk F (Env.seed F) (idRoute (layout F)) (seedCap F tail) := by
  apply CaptureRep.atRoles
  intro r m p
  rw [seedReadActual]
  cases m with
  | pos a => exact False.elim (StockArithmeticTerminal.badPositive ok a p.mem)
  | neg a =>
    obtain ⟨old,seat⟩ := readSeedCap F ok tail p
    change CellRep hk F (.neutral p) (seedCap F tail p.slot)
    rw [seat]
    exact .neutral p old (StockArithmeticTerminal.badNegative ok p.mem)

#print axioms CaptureRep.liftAmbient
#print axioms sourceSeedCapture
#print axioms CaptureRep.pulled
#print axioms captureInvoke
end Aperture.Tier.RigidLazyCompiler
