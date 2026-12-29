import FiniteOrderAnalysis.Internal.ApertureTelescopeVisible

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {a : Data vmax} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

theorem Safe.change (w : Safe M o G h x) (e : Equal M x f) :
    Safe M o G h f :=
  Test.subst (s := .nat) numerals
    (P := Safe M o G h) (visibleSafe (M:=M) (o:=o) h (root.next _) (Fields.fixed (root.next _) _ G)
      (.fresh _ _)) e w

theorem transfer {v : N} (p : Selected M G c i u) (l : Equal M i j) (q : Equal M u v) :
    Selected M G c j v := by
  have b := Fields.fixed (root.next .nat) (sig vmax) G
  have r : Test M .nat (fun t => Selected M G c t u) :=
    showSelection M c b (.fresh _ _) (.old (.fixed .nat u))
  have t : Test M .nat (fun x => Selected M G c j x) :=
    showSelection M c b (.old (.fixed .nat j)) (.fresh _ _)
  exact Test.subst (P := fun x => Selected M G c j x) numerals t q
    (Test.subst (P := fun x => Selected M G c x u) numerals r l p)

omit sol in
theorem atomGuard (g : Faces M o a) (p : Compat M G D m r) (v : Atoms M o G f) :
    Atoms M o D (a.guard h m r f) := by
  intro c j u e
  obtain ⟨i,w,t,q⟩ := g.retag _ _ _ _ _ _ _ e
  exact p.fw.selected t q (v c i u w)

def stage (b : Bool) (h : N) := if b then h.succ else h

theorem stageStep (b : Bool) (h : N) : stage b h.succ = (stage b h).succ := by
  cases b <;> rfl

theorem formStage {Y : Type} {p : Y → Assign.Map} {v : Y → N}
    (b : Bool) (f : Atom p .nat v) : Atom p .nat (fun y => stage b (v y)) := by
  cases b
  · exact f
  · exact f.next

theorem both {Y : Type} {p : Y → Assign.Map} {P : Bool → Y → Prop}
    (b : ∀ r, Form M p (P r)) : Form M p (fun y => ∀ r, P r y) :=
  (Form.conj (b false) (b true)).iffOf fun _ =>
    ⟨fun x r => by cases r; exact x.1; exact x.2,fun x => ⟨x false,x true⟩⟩

def Transfers (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (a : Data vmax)
    (h : N) (r s t : Bool) (G D : Store vmax) (m f : N) :=
  Compat M G D m r → Safe M o G (stage s h) f → Safe M o D (stage t h) (a.guard h m r f)

def Transport (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (a : Data vmax) (h : N) :=
  ∀ r s t G D m f, Transfers M o a h r s t G D m f

theorem formTransfers (b : Visible M o a) (r s t : Bool)
    {Y : Type} {v : Y → Assign.Map} {G D : Y → Store vmax} {n : Y → N}
    (p : Rich v) (g : Fields v (sig vmax) G) (q : Fields v (sig vmax) D) (u : Atom v .nat n) :
    Form M v (fun y => ∀ m f, Transfers M o a (n y) r s t (G y) (D y) m f) := by
  refine Form.every (s := .nat) numerals (F := fun m y => ∀ f,
    Transfers M o a (n y) r s t (G y) (D y) m f) ?_
  refine Form.every (s := .nat) (a := ext .nat v) numerals (F := fun f y =>
    Transfers M o a (n y.2) r s t (G y.2) (D y.2) y.1 f) ?_
  have l := (p.next .nat).next .nat
  have k := (g.pull (Lift.next v .nat)).pull (Lift.next _ .nat)
  have w := (q.pull (Lift.next v .nat)).pull (Lift.next _ .nat)
  refine Form.arr (formCompat M r l k w (.old (.fresh _ _)))
    (.arr (sol.known l k (formStage s u.old.old) (.fresh _ _)) ?_)
  have z := Form.some (M:=M) (a:=ext .nat (ext .nat v)) (s:=.nat) numerals
    (F := fun x y => Equal M (a.guard (n y.2.2) y.2.1 r y.1) x ∧
      Safe M o (D y.2.2) (stage t (n y.2.2)) x)
    (Form.conj (b.guard r (l.next _) u.old.old.old (.old (.old (.fresh _ _)))
      (.old (.fresh _ _)) (.fresh _ _))
      (sol.known (l.next _) (w.pull (Lift.next _ _)) (formStage t u.old.old.old) (.fresh _ _)))
  refine z.iffOf fun _ => ⟨?_,fun t => ⟨_,Equal.refl (by omega) _,t⟩⟩
  rintro ⟨x,j,l⟩
  exact Safe.change l (Equal.symm (by omega) j)

theorem formTransport (b : Visible M o a) : Test M .nat (Transport M o a) := by
  let P := fun (r s t : Bool) (y : Ob .nat × Unit) => ∀ G D m f,
    Transfers M o a y.1 r s t G D m f
  refine both (P := fun r y => ∀ s t, P r s t y) ?_
  intro r
  refine both (P := fun s y => ∀ t, P r s t y) ?_
  intro s
  refine both (P := P r s) ?_
  intro t
  refine Form.forEnvs (a := ext .nat base) (F := fun G y => ∀ D m f,
    Transfers M o a y.1 r s t G D m f) ?_
  intro Y v i e G g
  refine Form.forEnvs (a := v) (F := fun D y => ∀ m f,
    Transfers M o a (i y).1 r s t (G y) D m f) ?_
  intro X p j l D q
  exact formTransfers b r s t (l.rich (e.rich (root.next _))) (g.pull l) q (l (e (.fresh _ _)))

theorem transports (v : Visible M o a) (g : Faces M o a) : ∀ h, Transport M o a h := by
  apply Test.induct (by omega) (formTransport v)
  · rintro r s t G D m f p w
    have k : Atoms M o G f := by
      cases s
      · exact (sol.zero G f).mp w
      · exact ((sol.succ G .zero f).mp w).1
    cases t
    · exact (sol.zero D _).mpr (atomGuard g p k)
    · exact (sol.succ D .zero _).mpr ⟨atomGuard g p k,fun _ _ _ _ => g.offCall _ _ _ _ _,
        fun _ _ _ _ _ => g.offOpen _ _ _ _⟩
  intro h ih r s t G D m f p w
  rw [stageStep] at w ⊢
  have y := (sol.succ G _ _).mp w
  refine (sol.succ D _ _).mpr ⟨atomGuard g p y.1,?_,?_⟩
  · intro x e k post
    exact g.toCall _ _ _ _ _ _ (y.2.1 _ (ih (!r) t s _ _ _ _ p.flip e) _ fun u z =>
      g.transport _ _ _ _ _ (post _ (ih r s t _ _ _ _ p z)))
  · intro X H e k post
    obtain ⟨K,j⟩ := extend M (by omega) G X
    exact g.toOpen _ _ _ _ _ (y.2.2 X K j _ fun u z =>
      g.transport _ _ _ _ _ (post _ (ih r s t _ _ _ _ (p.lift j e) z)))

end Aperture.Names.Mixed.Telescopic
