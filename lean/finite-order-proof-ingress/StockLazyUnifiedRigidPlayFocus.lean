
import StockLazyUnifiedRigidPairExec

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open StockTheoryLeafEnvelope (Root)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code nextBad sourceScopes)
open StockLazyUnifiedPlay (PHead NHead PCore signedView heads playStep)
open StockArithmeticTerminal (bad badRoof)
open StockLazyUnifiedAdminDebt (cell positiveView negativeView)

theorem repPosView {root : Root} {k : Nat} {hk : 1 < k} {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {x : Data} (h : CellRep hk C p x) :
    ∃ head : PHead (Code root k) k C a,
      signedView p = ⟨a,0,.nil a,head⟩ ∧ CellRep hk C head.value x := by
  cases h with
  | castP older =>
    obtain ⟨part,seen,hold⟩ := repPosView older
    exact ⟨part,by unfold signedView; rw [seen]; rfl,hold⟩
  | clos l g e m rho h => exact ⟨_,rfl,.clos l g e m rho h⟩
  | pair i j f o l r => exact ⟨_,rfl,.pair i j f o l r⟩
  | posOut x => exact ⟨_,rfl,.posOut x⟩
  | deny o x => exact ⟨_,rfl,.deny o x⟩
termination_by sizeOf p

theorem repNegView {root : Root} {k : Nat} {hk : 1 < k} {C : Frame} {a : Form}
    {q : Cell (Code root k) k C (neg a)} {x : Data} (h : CellRep hk C q x) :
    ∃ head : NHead (Code root k) k C a,
      signedView q = ⟨a,0,.nil a,head⟩ ∧ CellRep hk C head.value x := by
  cases h with
  | castN older =>
    obtain ⟨part,seen,hold⟩ := repNegView older
    exact ⟨part,by unfold signedView; rw [seen]; rfl,hold⟩
  | neutral p e h => exact ⟨_,rfl,.neutral p e h⟩
  | split l g e m rho h => exact ⟨_,rfl,.split l g e m rho h⟩
  | negOut i rho h => exact ⟨_,rfl,.negOut i rho h⟩
  | affirm p => exact ⟨_,rfl,.affirm p⟩
  | stop x => exact ⟨_,rfl,.stop x⟩
termination_by sizeOf q

theorem readyPosView {root : Root} {k : Nat} {hk : 1 < k} {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {x : Data} (h : ReadyRep hk C p x) :
    ∃ head : PCore (Code root k) k C a,
      signedView p = ⟨a,0,.nil a,.core head⟩ ∧ ReadyRep hk C head.value x := by
  induction h with
  | affine older ih =>
    obtain ⟨head,orig,kept⟩ := ih
    exact ⟨head,by unfold signedView; rw [orig]; rfl,kept⟩
  | pair i j rho l r => exact ⟨_,rfl,.pair i j rho l r⟩
  | deny n => exact ⟨_,rfl,.deny n⟩

theorem exactPlayHeads {root : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
    {l : PHead (Code root k) k C a} {r : NHead (Code root k) k C a}
    (hp : signedView p = ⟨a,0,.nil a,l⟩) (hq : signedView q = ⟨a,0,.nil a,r⟩)
    (old : badRoof (bracket C) = true) :
    let ar := (heads (sourceScopes root k) l r (.nil a)).badSuccessor old
    nextBad hk (.play p q (.nil a)) old = .step ar.1 ar.2.1 ar.2.2 := by
  have e : playStep (sourceScopes root k) p q (.nil a) = heads (sourceScopes root k) l r (.nil a) := by
    unfold playStep
    rw [hp,hq]
    rfl
  rw [StockLazyUnifiedFront.actual_bad_play]
  exact congrArg (fun action => let v := action.badSuccessor old;
    StockLazyUnifiedFront.BadResult.step v.1 v.2.1 v.2.2) e

theorem rawNegOut (i : Nat) (ρ : Aperture.Pure.Oracle.Env) (x : Data) :
    FocusSpan 4 (.invoke (.clos (negOutBody i) ρ) x)
      (.invoke (ρ i) (readyWrap x ρ)) := by
  refine .beta (.bind (x:=readyWrap x ρ) (h:=1) (n:=1) ?_ (.call (.empty _)))
  intro stream
  exact Actual.lam

theorem rawReady (x n : Data) (ρ : Aperture.Pure.Oracle.Env) :
    FocusSpan 2 (.invoke (readyWrap x ρ) n) (.invoke n x) :=
  .beta (.call (.empty _))

theorem rawInvoke (m : Pgm) (ρ : Aperture.Pure.Oracle.Env) (x : Data) :
    FocusSpan 1 (.invoke (.clos m ρ) x) (.run m (extend x ρ)) := .beta (.empty _)

theorem playCaptureClosure {root : Root} {k : Nat} (hk : 1 < k) {C F : Frame}
    {G : List Ty} {a : Form} {r : Role} {L : Code root k (⟨r,neg a⟩::F)} {g : CEnv root k C F}
    {body : Body (⟨r,neg a⟩::F)} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (em : Emits hk L body) (c : CaptureRep hk C g m rho)
    {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
    (left : signedView p = ⟨a,0,.nil a,.clos L g⟩) {x : Data} (right : CellRep hk C q x)
    (old : badRoof (bracket C) = true) :
    FirstJob hk (.play p q (.nil a)) (.invoke (.clos (body.rehost (m.push (N (V a)))).1 rho) x) old := by
  obtain ⟨view,opened,owned⟩ := repNegView right
  have hkq := c.received (f:=⟨r,neg a⟩) (.castN owned)
  exact ⟨C,_,old,_,1,exactPlayHeads hk left opened old, .exec em hkq, rawInvoke _ _ _,by intro no; cases no⟩

theorem actualModalPosOut {root : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
    {w : Cell (Code root k) k C (neg (.neg a))}
    (left : signedView p = ⟨a,0,.nil a,.posOut w⟩)
    {data arg : Data} (oldOwner : CellRep hk C w data) (actual : CellRep hk C q arg)
    (old : badRoof (bracket C) = true) :
    FirstJob hk (.play p q (.nil a)) (.invoke data arg) old := by
  obtain ⟨view,opened,owned⟩ := repNegView actual
  refine ⟨C,_,old,_,0,exactPlayHeads hk left opened old,
    .receive (.deny (.castN owned)) oldOwner, .empty _,?_⟩
  intro _
  apply ZeroMove.play
  have cp : cell p = 2 + cell w := (positiveView p).symm.trans
    (congrArg (fun x : StockLazyUnifiedPlay.View (PHead (Code root k) k C) a =>
      cell x.head.value) left)
  have cq : cell q = cell view.value := (negativeView q).symm.trans
    (congrArg (fun x : StockLazyUnifiedPlay.View (NHead (Code root k) k C) a =>
      cell x.head.value) opened)
  simp only [cell,cp,cq]
  omega

#print axioms repPosView
#print axioms repNegView
#print axioms readyPosView
#print axioms playCaptureClosure
#print axioms actualModalPosOut
end Aperture.Tier.RigidLazyCompiler
