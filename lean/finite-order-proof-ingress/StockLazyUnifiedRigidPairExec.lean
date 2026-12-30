
import StockLazyUnifiedRigidFocus

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code revealHead next)
open StockArithmeticTerminal (badRoof)

theorem routeExt {G D : List Ty} (u v : Route G D) (e : u.slot = v.slot) : u = v := by
  cases u
  cases v
  cases e
  rfl

theorem pushedOlder {G D : List Ty} (m : Route G D) (a : Ty) :
    routeAfter (weaken G a) (m.push a) = routeAfter m (weaken D a) := by
  apply routeExt
  rfl

theorem swappedCapture {F G : List Ty} (m : Route F G) (a b p : Ty) :
    routeAfter (swapPush F a b p) (((m.push p).push a).push b) =
      routeAfter ((m.push b).push a) (swapPush G a b p) := by
  apply routeExt
  funext i
  rcases i with _|_|_ <;> rfl

def handRightBody {F : Frame} {G : List Ty} {a b : Form} {r : Role}
    (R : Body (⟨r,neg b⟩::F)) (m : Route (layout F) G) :
    Term (N (V b)::P (V a)::G) :=
  R.rehost ((routeAfter m (weaken G (P (V a)))).push (N (V b)))

theorem handRightBody_exact {F : Frame} {G : List Ty} {a b : Form} {r : Role}
    (R : Body (⟨r,neg b⟩::F)) (m : Route (layout F) G) :
    (rightBody (a:=a) R).rehost ((m.push (P (V a))).push (N (V b))) =
      handRightBody (a:=a) R m := by
  unfold rightBody handRightBody Term.rehost
  change (R.2.transport ((weaken (layout F) (P (V a))).push (N (V b)))).2.transport _ = _
  erw [rehostTwice]
  erw [routeAfter_push,pushedOlder]

theorem liftPair_exact {F : Frame} {G : List Ty} {a b : Form} {l r : Role}
    (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F)) (m : Route (layout F) G) :
    (openedBody K).rehost (((m.push (Pair (V a) (V b))).push (P (V a))).push (P (V b))) =
      liftPairBody K m := by
  unfold openedBody liftPairBody Term.rehost
  change (K.2.transport (swapPush (layout F) (P (V a)) (P (V b)) (Pair (V a) (V b)))).2.transport _ = _
  erw [rehostTwice]
  erw [swappedCapture] <;> rfl

theorem andRBody_exact {F : Frame} {G : List Ty} {a b : Form} {l r src : Role}
    (q : Read F src (neg (.conj a b))) (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (m : Route (layout F) G) :
    ((andR q L R).rehost m).1 =
      .bind (.bind (.lam (L.rehost (m.push (N (V a)))).1)
        (.bind (.lam (handRightBody (a:=a) R m).1) (.lam (Source.AndIntro.pairBody 1 0))))
        (.call (m.slot q.slot+1) 0) := by
  rw [← handRightBody_exact (a:=a) R m]
  rfl

theorem andLBody_exact {F : Frame} {G : List Ty} {a b : Form} {l r src : Role}
    (q : Read F src (pos (.conj a b))) (K : Body (⟨l,pos a⟩::⟨r,pos b⟩::F))
    (m : Route (layout F) G) :
    ((andL q K).rehost m).1 =
      .bind (.lam (Source.AndIntro.openBoth 0 (liftPairBody K m).1)) (.call (m.slot q.slot+1) 0) := by
  rw [← liftPair_exact K m]
  rfl

theorem foundPairExec {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {u : Code root k F} {g : CEnv root k C F} {m : Route (layout F) G}
    {rho : Aperture.Pure.Oracle.Env} {b : Body F} (fit : CaptureRep hk C g m rho)
    (e : Emits hk u b) (roof : badRoof (bracket C) = true)
    (yesPair : match revealHead hk u with
      | .rule (.andT ..) | .rule (.andF ..) => True
      | _ => False) :
    FirstJob hk (.exec u g) (.run (b.rehost m).1 rho) roof := by
  cases e with
  | @andR _ a b src l r _ L R pl pr d head left right =>
    let p := Data.clos (pl.rehost (m.push (N (V a)))).1 rho
    let s := extend p rho
    let q := Data.clos (handRightBody (a:=a) pr m).1 s
    let both := extend q s
    let pair := Data.clos (Source.AndIntro.pairBody 1 0) both
    have plRep : CellRep hk C (.clos L g) p := .clos L g left m rho fit
    have prRep : CellRep hk C (.clos R g) q :=
      .clos R g right (routeAfter m (weaken G (P (V a)))) s (fit.park _ p)
    have composed : ReadyRep hk C (.pair (.clos L g) (.clos R g)) pair :=
      .pair 1 0 both plRep prRep
    refine ⟨C,_,roof,_,7,foundExec hk _ g _ head roof,.receive composed (fit.atRead d),?_,by intro no; cases no⟩
    rw [andRBody_exact]
    refine .bind (h:=5) (n:=1) (x:=pair) ?_ (.call (.empty _))
    intro stream
    exact Actual.bind Actual.lam (Actual.bind Actual.lam Actual.lam)
  | @andL _ a b src l r _ K d q head e =>
    let thunk := Data.clos (Source.AndIntro.openBoth 0 (liftPairBody d m).1) rho
    have brace : CellRep hk C (.split K g) thunk := .split K g e m rho fit
    refine ⟨C,_,roof,_,3,foundExec hk _ g _ head roof,.apply (fit.atRead q) brace,?_,by intro no; cases no⟩
    rw [andLBody_exact]
    exact .bind (h:=1) (n:=1) (fun _ => Actual.lam) (.call (.empty _))
  | thin m h | cut _ h | notT _ h | notF _ h | identHead _ _ h | identRule _ _ h | bot _ h =>
    rw [h] at yesPair
    contradiction

theorem anyRigidExec {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {u : Code root k F} {g : CEnv root k C F} {m : Route (layout F) G}
    {rho : Aperture.Pure.Oracle.Env} {b : Body F} (fit : CaptureRep hk C g m rho)
    (e : Emits hk u b) (roof : badRoof (bracket C) = true) :
    FirstJob hk (.exec u g) (.run (b.rehost m).1 rho) roof := by
  cases h : revealHead hk u with
  | ident _ _ | demand _ _ | guard _ _ | uncompiled _ _ => exact atomExec fit e roof (by simp [h])
  | rule i =>
    cases i with
    | andT | andF => exact foundPairExec fit e roof (by simp [h])
    | _ => exact atomExec fit e roof (by simp [h])

#print axioms andRBody_exact
#print axioms andLBody_exact
#print axioms anyRigidExec
end Aperture.Tier.RigidLazyCompiler
