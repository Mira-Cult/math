import FiniteOrderAnalysis.Internal.ApertureHeightLocal

/-! Guard installation, inspection and the two polarities of a hit.
The ambient numerical index and payload equalities are diagram
equalities; no injectivity of raw term names is assumed. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {a : Data vmax}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

theorem Safe.change (b : Visible M o) (w : Safe M o G h x) (e : Equal M x f) :
    Safe M o G h f :=
  Test.subst (s := .nat) numerals
    (P := Safe M o G h) (visibleSafe b h (root.next _) (Fields.fixed (root.next _) _ G)
      (.fresh _ _)) e w

theorem transfer {v : N} (p : Selected M G c i u) (l : Equal M i j) (q : Equal M u v) :
    Selected M G c j v := by
  have b := Fields.fixed (root.next .nat) (signature (vmax+3)) G
  have r : Test M .nat (fun t => Selected M G c t u) :=
    showSelection M c b (.fresh _ _) (.old (.fixed .nat u))
  have t : Test M .nat (fun x => Selected M G c j x) :=
    showSelection M c b (.old (.fixed .nat j)) (.fresh _ _)
  exact Test.subst (P := fun x => Selected M G c j x) numerals t q
    (Test.subst (P := fun x => Selected M G c x u) numerals r l p)

theorem atomGuard (g : Faces M o a) (p : Compat M G D m r) (v : Atoms M o G f) :
    Atoms M o D (a.guard h m r f) := by
  intro c j u e
  obtain ⟨i,w,t,q⟩ := g.retag _ _ _ _ _ _ _ e
  exact p.fw.selected t q (v c i u w)

theorem guard (g : Faces M o a) (p : Compat M G D m r) (l : h ≤ s) (w : h ≤ t)
    (v : Safe M o G s f) : Safe M o D t (a.guard h m r f) := by
  induction h generalizing G D m r s t f with
  | zero =>
    cases t with
    | zero => exact atomGuard g p v.atom
    | succ => exact ⟨atomGuard g p v.atom,
        fun _ _ _ _ => g.offCall _ _ _ _ _,fun _ _ _ _ _ => g.offOpen _ _ _ _⟩
  | succ h ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        have u := Nat.le_of_succ_le_succ l
        have b := Nat.le_of_succ_le_succ w
        refine ⟨atomGuard g p v.atom,?_,?_⟩
        · intro x e k post
          exact g.toCall _ _ _ _ _ _ (v.2.1 _ (ih p.flip b u e) _ fun y z =>
            g.transport _ _ _ _ _ (post _ (ih p u b z)))
        · intro X H e k post
          obtain ⟨K,j⟩ := extend M (by omega) G X
          exact g.toOpen _ _ _ _ _ (v.2.2 X K j _ fun y z =>
            g.transport _ _ _ _ _ (post _ (ih (p.lift j e) u b z)))

theorem install (g : Faces M o a) (v : Safe M o G (d+1) f) :
    Safe M o G d (wrap a d f) :=
  guard g (self M G) (Nat.le_succ d) (Nat.le_refl d) v

theorem inspect (g : Faces M o a) (v : Safe M o G d f) :
    Safe M o G (d+1) (wrap a d f) :=
  guard g (self M G) (Nat.le_refl d) (Nat.le_succ d) v

theorem tagSafe (g : Faces M o a) (w : Selected M G c (skip z .zero) u) :
    Safe M o G d (wrap a d (a.tag c z u)) := by
  apply install g
  refine ⟨?_,fun _ _ _ _ => g.tagCall _ _ _ _ _,fun _ _ _ _ _ => g.tagOpen _ _ _ _⟩
  intro b i v p
  obtain ⟨rfl,l,q⟩ := g.tag _ _ _ _ _ _ p
  exact transfer w (Equal.symm (by omega) l) (Equal.symm (by omega) q)

def side (r : Bool) (G D : Store vmax) := if r then D else G

theorem hit (g : Faces M o a) (p : Scope M o d T z G D)
    (v : Safe M o (side r G D) d f) (k : N)
    (post : ∀ y, Safe M o (side r D G) d y → o.run y k) :
    Hit o a d z r c f k := by
  intro ok
  obtain ⟨H,t,e⟩ := p.support c ok
  cases r
  · intro u x
    exact post _ (guard g e (Nat.le_refl _) (Nat.le_refl _)
      ((t u).mp ((inspect g v).atom _ _ _ x)))
  · exact post _ (tagSafe g ((t _).mpr (guard g e.flip (Nat.le_refl _) (Nat.le_refl _) v)))

end Aperture.Names.Mixed.Height
