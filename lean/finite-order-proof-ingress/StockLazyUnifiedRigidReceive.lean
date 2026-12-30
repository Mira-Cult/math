
import StockLazyUnifiedRigidPlayFocus

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code nextBad sourceScopes)
open StockLazyUnifiedPlay (PHead NHead PCore signedView heads playStep newRole)
open StockArithmeticTerminal (bad badRoof badCons)
open StockLazyUnifiedAdminDebt (cell positiveView negativeView)

theorem openFocus (ρc ρp : Env) (i a b : Nat) (M : Pgm)
    (selected : ρc i = .clos (Source.AndIntro.pairBody a b) ρp) :
    FocusSpan 10 (.run (Source.AndIntro.openBoth i M) ρc)
      (.run M (extend (ρp b) (extend (ρp a) ρc))) := by
  let cb := Data.clos (.lam M) ρc
  let partClosure := Data.clos M (extend (ρp a) ρc)
  refine .bind (x:=cb) (h:=1) (n:=8) (fun _ => Actual.lam) (.call ?_)
  change FocusSpan 7 (.invoke (ρc i) cb) _
  rw [selected]
  refine .beta (.bind (x:=partClosure) (h:=3) (n:=2) ?_ (.call (.beta (.empty _))))
  intro stream
  exact .call (.beta .lam)

theorem forkSeatFocus (ρp σ : Env) (i j : Nat) (n : Data) (choice : Bool) :
    FocusSpan 12 (.invoke (forkSeat choice n σ) (.clos (Source.AndIntro.pairBody i j) ρp))
      (.invoke (if choice then ρp j else ρp i) n) := by
  let cap := extend (.clos (Source.AndIntro.pairBody i j) ρp) (extend n σ)
  let child := (.call (if choice then 0 else 1) 3 : Pgm)
  apply FocusSpan.beta
  change FocusSpan (10+1) (.run (Source.AndIntro.openBoth 0 child) cap) _
  refine .comp (n:=10) (h:=1) (openFocus cap ρp 0 i j child rfl) ?_
  cases choice <;> exact .call (.empty _)

theorem receiveNegOut {root : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
    {body : PCore (Code root k) k C a} {w : Cell (Code root k) k C (pos (.neg a))}
    (hp : signedView p = ⟨a,0,.nil a,.core body⟩) (hq : signedView q = ⟨a,0,.nil a,.negOut w⟩)
    {x : Data} (prov : ReadyRep hk C body.value x)
    (i : Nat) (ρ : Env) (exactOwner : CellRep hk C w (ρ i)) (old : badRoof (bracket C) = true) :
    FirstJob hk (.play p q (.nil a)) (.invoke (.clos (negOutBody i) ρ) x) old :=
  ⟨C,_,old,_,4,exactPlayHeads hk hp hq old,
    .apply exactOwner (.affirm (.castP (prov.pack ρ))),rawNegOut i ρ x,by intro no; cases no⟩

theorem receiveDenyAffirm {root : Root} {k : Nat} (hk : 1 < k) {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos (.neg a))} {q : Cell (Code root k) k C (neg (.neg a))}
    {n : Cell (Code root k) k C (neg a)} {w : Cell (Code root k) k C (pos a)}
    (hp : signedView p = ⟨.neg a,0,.nil _,.core (.deny n)⟩)
    (hq : signedView q = ⟨.neg a,0,.nil _,.core (.affirm w)⟩)
    {x y : Data} (prov : CellRep hk C n x) (rec : CellRep hk C w y) (old : badRoof (bracket C) = true) :
    FirstJob hk (.play p q (.nil (RichGentzen.E.neg a))) (.invoke y x) old := by
  refine ⟨C,_,old,_,0,exactPlayHeads hk hp hq old,.apply rec prov,.empty _,?_⟩
  intro _
  apply ZeroMove.play
  have cp : cell p = 1 + cell n := (positiveView p).symm.trans
    (congrArg (fun x : StockLazyUnifiedPlay.View (PHead (Code root k) k C) (.neg a) =>
      cell x.head.value) hp)
  have cq : cell q = 1 + cell w := (negativeView q).symm.trans
    (congrArg (fun x : StockLazyUnifiedPlay.View (NHead (Code root k) k C) (.neg a) =>
      cell x.head.value) hq)
  simp only [cp,cq]
  omega

theorem swappedTwoReads {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {a b : Form} {l r : Role} {g : CEnv root k C F} {rho : Env} {m : Route (layout F) G}
    {u : Cell (Code root k) k C (pos a)} {v : Cell (Code root k) k C (pos b)}
    {x y d : Data} (cap : CaptureRep hk C g m rho) (L : CellRep hk C u x) (R : CellRep hk C v y) :
    CaptureRep hk C (.cons (r:=⟨l,pos a⟩) u (.cons (r:=⟨r,pos b⟩) v g))
      (routeAfter ((m.push (P (V b))).push (P (V a)))
        (swapPush G (P (V a)) (P (V b)) (Pair (V a) (V b)))) (extend y (extend x (extend d rho))) := by
  apply CaptureRep.atRoles
  intro src s read
  rcases read with ⟨i,hit⟩
  rcases i with _|_|j
  · have e := Option.some.inj hit
    cases e
    exact L
  · have e := Option.some.inj hit
    cases e
    exact R
  · exact cap.atRead ⟨j,hit⟩

theorem receivePairSplit {root : Root} {k : Nat} (hk : 1 < k) {C F : Frame} {G : List Ty}
    {a b : Form} {l r : Role} {K : Code root k (⟨l,pos a⟩::⟨r,pos b⟩::F)}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Env}
    {p : Cell (Code root k) k C (pos (.conj a b))}
    {q : Cell (Code root k) k C (neg (.conj a b))}
    {u : Cell (Code root k) k C (pos a)} {v : Cell (Code root k) k C (pos b)}
    (hp : signedView p = ⟨.conj a b,0,.nil _,.core (.pair u v)⟩)
    (hq : signedView q = ⟨.conj a b,0,.nil _,.core (.split K g)⟩)
    {body : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)} (written : Emits hk K body)
    (cap : CaptureRep hk C g m rho)
    (i j : Nat) (ρp : Env)
    (L : CellRep hk C u (ρp i)) (R : CellRep hk C v (ρp j))
    (old : badRoof (bracket C) = true) :
    FirstJob hk (.play p q (.nil (RichGentzen.E.conj a b)))
      (.invoke (.clos (Source.AndIntro.openBoth 0 (liftPairBody body m).1) rho)
        (.clos (Source.AndIntro.pairBody i j) ρp)) old := by
  let pair := Data.clos (Source.AndIntro.pairBody i j) ρp
  have core := swappedTwoReads (l:=l) (r:=r) (d:=pair) cap L R
  exact ⟨C,_,old,_,11,exactPlayHeads hk hp hq old,.exec written core,
    .beta (openFocus (extend pair rho) ρp 0 i j (liftPairBody body m).1 rfl),by intro no; cases no⟩

#print axioms openFocus
#print axioms forkSeatFocus
#print axioms receiveNegOut
#print axioms receiveDenyAffirm
#print axioms receivePairSplit
end Aperture.Tier.RigidLazyCompiler
