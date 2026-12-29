import FiniteOrderAnalysis.Internal.ApertureTelescopeHits

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {a : Data vmax} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

def Wiring (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (d h : N) (r : Bool) :=
  ∀ T G D z f, Scope M o d T z G D → Safe M o (side r G D) d f →
    Good o (.wire h z r) f (Safe M o (side r D G) d)

theorem onSide {Y : Type} {v : Y → Assign.Map} {G D : Y → Store vmax} (r : Bool)
    (g : Fields v (sig vmax) G) (w : Fields v (sig vmax) D) :
    Fields v (sig vmax) (fun y => side r (G y) (D y)) := by
  cases r
  · exact g
  · exact w

theorem formWiring (b : Visible M o a) (d : N) :
    Test M .nat (fun h => ∀ r, Wiring M o d h r) := by
  refine both (p:=ext .nat base) (P := fun r y => Wiring M o d y.1 r) ?_
  intro r
  let P (h : N) (T G D : Store vmax) (z f : N) :=
    Scope M o d T z G D → Safe M o (side r G D) d f →
      Good o (.wire h z r) f (Safe M o (side r D G) d)
  refine Form.forEnvs (a:=ext .nat base) (F:=fun T y => ∀ G D z f, P y.1 T G D z f) ?_
  intro X c i l T w
  refine Form.forEnvs (a:=c) (F:=fun G x => ∀ D z f, P (i x).1 (T x) G D z f) ?_
  intro Y v j e G t
  refine Form.forEnvs (a:=v) (F:=fun D y => ∀ z f,
    P (i (j y)).1 (T (j y)) (G y) D z f) ?_
  intro Z u k s D q
  refine Form.every (s:=.nat) (a:=u) numerals (F:=fun z y => ∀ f,
    P (i (j (k y))).1 (T (j (k y))) (G (k y)) (D y) z f) ?_
  refine Form.every (s:=.nat) (a:=ext .nat u) numerals (F:=fun f y =>
    P (i (j (k y.2))).1 (T (j (k y.2))) (G (k y.2)) (D y.2) y.1 f) ?_
  have p := ((s.rich (e.rich (l.rich (root.next _)))).next .nat).next .nat
  have g := ((t.pull s).pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  have v' := (q.pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  refine Form.arr (formScope (M:=M) (o:=o) d p
    ((((w.pull e).pull s).pull (Lift.next _ _)).pull (Lift.next _ _)) g v'
    (.old (.fresh _ _))) ?_
  refine Form.arr (visibleSafe (M:=M) (o:=o) d p (onSide r g v') (.fresh _ _)) ?_
  exact visibleGood b d (x:=Prod.fst)
    (op:=fun y => .wire (i (j (k y.2.2))).1 y.2.1 r) p (onSide r v' g)
    (@b.wire r _ (ext .nat (ext .nat (ext .nat u))) (fun y => (i (j (k y.2.2.2))).1)
      (fun y => y.2.2.1) (fun y => y.2.1) Prod.fst (p.next _) (.old (.old (.old (s (e (l (.fresh _ _)))))))
      (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _))

theorem blank (b : Local M o a d) (p : Scope M o d T z G D)
    (v : Safe M o (side r G D) d f) :
    Safe M o (side r D G) d (a.guard d (gapNum M z) (!r) f) := by
  cases r
  · exact guard b p.blank.flip v
  · exact guard b p.blank v

theorem wires (b : Local M o a d) : ∀ h r, Wiring M o d h r := by
  apply Test.induct (by omega) (formWiring b.visible d)
  · intro r T G D z f p v k post
    exact b.wires.zero _ _ _ _ (post _ (blank b p v)) (fun _ => hit b p v k post)
  intro n ih r T G D z f p v k post
  refine b.wires.succ _ _ _ _ _ (post _ (blank b p v)) (fun _ => hit b p v k post) ?_ ?_
  · apply post
    apply install b
    refine ⟨fun _ _ _ l => (b.wires.arr _ _ _ _ _ _ _ l).elim,?_,
      fun _ _ _ _ _ => b.wires.arrOpen _ _ _ _ _⟩
    intro x u k next
    apply b.wires.arrCall
    have q : Safe M o (side (!r) G D) d x := by cases r <;> exact u
    apply ih (!r) T G D z x p q
    intro y w
    have t : Safe M o (side r G D) d y := by cases r <;> exact w
    exact (inspect b v).2.1 y t _ (fun y h => ih r T G D z y p h k next)
  · apply post
    apply install b
    refine ⟨fun _ _ _ l => (b.wires.paired _ _ _ _ _ _ _ l).elim,
      fun _ _ _ _ => b.wires.pairedCall _ _ _ _ _ _,?_⟩
    intro A H u k next
    apply b.wires.pairedOpen
    obtain ⟨K,q⟩ := extend M (by omega) (side r G D) A
    apply (inspect b v).2.2 A K q
    intro y w
    cases r
    · exact ih false T K H z.succ y (p.ext q u) w k next
    · exact ih true T H K z.succ y (p.ext u q) w k next

end Aperture.Names.Mixed.Telescopic
