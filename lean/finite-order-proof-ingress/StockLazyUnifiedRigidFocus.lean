
import StockLazyUnifiedRigidRepresent
import StockLazyUnifiedRigidFocusSpan
import StockLazyUnifiedRigidStutter

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher (Route)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Env)
open StockLazyUnifiedFront (Code next nextBad revealHead)
open StockLazyUnifiedCommand (Cmd)
open StockArithmeticTerminal (bad badRoof)

inductive ReadyRep {root : Root} {k : Nat} (hk : 1 < k) (C : Frame) :
    {a : Form} → Cell (Code root k) k C (pos a) → Data → Prop where
  | pair {a b : Form} {u : Cell (Code root k) k C (pos a)} {v : Cell (Code root k) k C (pos b)}
      (i j : Nat) (rho : Aperture.Pure.Oracle.Env) :
      CellRep hk C u (rho i) → CellRep hk C v (rho j) →
      ReadyRep hk C (.pair u v) (.clos (Source.AndIntro.pairBody i j) rho)
  | deny {a : Form} {n : Cell (Code root k) k C (neg a)} {d : Data} :
      CellRep hk C n d → ReadyRep hk C (.deny n) d
  | affine {a : Form} {p : Cell (Code root k) k C (pos a)} {d : Data} :
      ReadyRep hk C p d → ReadyRep hk C (.castP (.nil a) p) d

theorem ReadyRep.pack {root : Root} {k : Nat} {hk : 1 < k} {C : Frame} {a : Form}
    {p : Cell (Code root k) k C (pos a)} {d : Data}
    (x : ReadyRep hk C p d) (older : Aperture.Pure.Oracle.Env) :
    CellRep hk C p (readyWrap d older) := by
  induction x with
  | pair i j rho u v => exact .pair i j rho older u v
  | deny h => exact .deny older h
  | affine f ih => exact .castP ih

/-- The real program can be entering a lexical producer, or already
at the selected return of an emitted pair/negative contributor. -/
inductive AtJob {root : Root} {k : Nat} (hk : 1 < k) (C : Frame) :
    Cmd (Code root k) k C → Job → Prop where
  | exec {F : Frame} {G : List Ty} {u : Code root k F} {b : Body F} {g : CEnv root k C F}
      {m : Route (layout F) G} {ρ : Aperture.Pure.Oracle.Env} :
      Emits hk u b → CaptureRep hk C g m ρ →
      AtJob hk C (.exec u g) (.run (b.rehost m).1 ρ)
  | apply {a : Form} {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
      {x y : Data} : CellRep hk C p x → CellRep hk C q y →
      AtJob hk C (.play p q (.nil a)) (.invoke x y)
  | receive {a : Form} {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg a)}
      {d n : Data} : ReadyRep hk C p d → CellRep hk C q n →
      AtJob hk C (.play p q (.nil a)) (.invoke n d)

def FirstJob {root : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    (c : Cmd (Code root k) k C) (job : Job) (roof : badRoof (bracket C) = true) :=
  ∃ (D : Frame) (c' : Cmd (Code root k) k D) (roof' : badRoof (bracket D) = true)
    (target : Job) (ticks : Nat),
    nextBad hk c roof = .step D c' roof' ∧ AtJob hk D c' target ∧ FocusSpan ticks job target ∧ (ticks = 0 → ZeroMove hk c c')

theorem goIsBad {root : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    {c c' : Cmd (Code root k) k C} (quiet : next hk c = .act (.go c'))
    (roof : badRoof (bracket C) = true) : nextBad hk c roof = .step C c' roof := by
  simp only [nextBad,quiet,StockLazyUnifiedPlay.Action.badSuccessor]

theorem foundExec {root : Root} {k : Nat} (hk : 1 < k) {C F : Frame} (u : Code root k F)
    (g : CEnv root k C F) (f : StockLazyUnifiedCommand.Instr (Code root k) k F)
    (head : revealHead hk u = .rule f) (roof : badRoof (bracket C) = true) :
    nextBad hk (.exec u g) roof = .step C (StockLazyUnifiedCommand.exec f g) roof := by
  apply goIsBad
  simp only [next,head]

theorem captureAffirmAlias {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {g : CEnv root k C F} {m : Route (layout F) G} {rho : Aperture.Pure.Oracle.Env}
    (f : CaptureRep hk C g m rho) {a : Form} {src r : Role} (read : Read F src (neg (.neg a))) :
    CaptureRep hk C (.cons (r:=⟨r,pos a⟩) (.posOut (g.read read)) g)
      (routeAfter (aliasNotF read) m) rho := by
  apply CaptureRep.atRoles
  intro r s p
  rcases p with ⟨i,hit⟩
  cases i with
  | zero =>
    have e : (⟨_,pos a⟩ : Row) = ⟨r,s⟩ := Option.some.inj hit
    cases e
    exact .posOut (f.atRead read)
  | succ j => exact f.atRead ⟨j,hit⟩

theorem atomExec {root : Root} {k : Nat} {hk : 1 < k} {C F : Frame} {G : List Ty}
    {u : Code root k F} {g : CEnv root k C F} {m : Route (layout F) G}
    {rho : Aperture.Pure.Oracle.Env} {b : Body F} (fit : CaptureRep hk C g m rho)
    (e : Emits hk u b) (roof : badRoof (bracket C) = true)
    (noPair : match revealHead hk u with
      | .rule (.andT ..) | .rule (.andF ..) => False
      | _ => True) :
    FirstJob hk (.exec u g) (.run (b.rehost m).1 rho) roof := by
  cases e with
  | thin mp head child =>
    rename_i D y v
    have new := fit.pulled mp
    refine ⟨C,_,roof,_,0,foundExec hk _ g _ head roof,.exec child new,?_,fun _ => .thin mp g head⟩
    have exactBody := congrArg Sigma.fst (rehostTwice v.2 (pull mp) m)
    simpa only [Term.rehost,exactBody] using (FocusSpan.empty (.run (v.rehost (routeAfter (pull mp) m)).1 rho))
  | @cut _ a l r _ L R pl pr good head left right =>
    let value := Data.clos (pl.rehost (m.push (N (V a)))).1 rho
    have born : CellRep hk C (.clos L g) value := .clos L g left m rho fit
    have newer := fit.received (f:=⟨r,pos a⟩) born
    refine ⟨C,_,roof,_,2,foundExec hk _ g _ head roof,.exec right newer,?_,by intro no; cases no⟩
    exact .bind (h:=1) (n:=0) (fun _ => Actual.lam) (.empty _)
  | andR q head => rw [head] at noPair; contradiction
  | andL q head => rw [head] at noPair; contradiction
  | @notT _ a f r _ K payload q head own =>
    let d := Data.clos (negOutBody (m.slot q.slot)) rho
    have val : CellRep hk C (.negOut (g.read q)) d := .negOut _ _ (fit.atRead q)
    have newer := fit.received (f:=⟨r,neg a⟩) val
    refine ⟨C,_,roof,_,2,foundExec hk _ g _ head roof,.exec own newer,?_,by intro no; cases no⟩
    exact .bind (h:=1) (n:=0) (fun _ => Actual.lam) (.empty _)
  | @notF _ a f r _ K payload q head own =>
    have newer := captureAffirmAlias (r:=r) fit q
    refine ⟨C,_,roof,_,0,foundExec hk _ g _ head roof,.exec own newer,?_,fun _ => .notF q g head⟩
    have exactBody := congrArg Sigma.fst (rehostTwice payload.2 (aliasNotF q) m)
    change FocusSpan 0 (.run ((payload.rehost (aliasNotF q)).rehost m).1 rho) _
    erw [exactBody]
    exact .empty _
  | identHead p q head =>
    have two : next hk (.exec u g) = .act (.go (.play (g.read p) (g.read q) (.nil _))) := by simp only [next,head]
    refine ⟨C,_,roof,_,1,goIsBad hk two roof,.apply (fit.atRead p) (fit.atRead q),?_,by intro no; cases no⟩
    exact .call (.empty _)
  | identRule p q head =>
    refine ⟨C,_,roof,_,1,foundExec hk _ g _ head roof,.apply (fit.atRead p) (fit.atRead q),?_,by intro no; cases no⟩
    exact .call (.empty _)
  | bot p head =>
    let stop := Data.clos (.ret 0) rho
    refine ⟨C,_,roof,_,3,foundExec hk _ g _ head roof,.apply (fit.atRead p) (.stop rho),?_,by intro no; cases no⟩
    exact .bind (h:=1) (n:=1) (fun _ => Actual.lam) (.call (.empty _))

#print axioms atomExec
end Aperture.Tier.RigidLazyCompiler
