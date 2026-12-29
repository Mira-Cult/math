import FiniteOrderAnalysis.Internal.ApertureTelescopeGuard

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {a : Data vmax} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

theorem guard (b : Local M o a d) (p : Compat M G D m r)
    (v : Safe M o G d f) : Safe M o D d (a.guard d m r f) :=
  transports b.visible b.faces d r false false _ _ _ _ p v

theorem install (b : Local M o a d)
    (v : Layer M o (fun H => Safe M o H d) G f) : Safe M o G d (wrap M a d f) :=
  transports b.visible b.faces d false true false _ _ _ _ (self M G) ((sol.succ G d f).mpr v)

theorem inspect (b : Local M o a d) (v : Safe M o G d f) :
    Layer M o (fun H => Safe M o H d) G (wrap M a d f) :=
  (sol.succ G d _).mp (transports b.visible b.faces d false false true _ _ _ _ (self M G) v)

theorem tagSafe (g : Local M o a d) (w : Selected M G c (z) u) :
    Safe M o G d (wrap M a d (a.tag c z u)) := by
  apply install g
  refine ⟨?_,fun _ _ _ _ => g.faces.tagCall _ _ _ _ _,fun _ _ _ _ _ => g.faces.tagOpen _ _ _ _⟩
  intro b i v p
  obtain ⟨rfl,l,q⟩ := g.faces.tag _ _ _ _ _ _ p
  exact transfer w (Equal.symm (by omega) l) (Equal.symm (by omega) q)

def side (r : Bool) (G D : Store vmax) := if r then D else G

theorem hit (g : Local M o a d) (p : Scope M o d T z G D)
    (v : Safe M o (side r G D) d f) (k : N)
    (post : ∀ y, Safe M o (side r D G) d y → o.run y k) :
    Hit M o a d z r c f k := by
  intro ok
  obtain ⟨H,t,e⟩ := p.support c ok
  cases r
  · intro u x
    exact post _ (guard g e
      ((t u).mp ((inspect g v).1 _ _ _ x)))
  · exact post _ (tagSafe g ((t _).mpr (guard g e.flip v)))

end Aperture.Names.Mixed.Telescopic
