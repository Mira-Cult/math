import FiniteOrderAnalysis.Internal.ApertureHeightWire

/-! Closure of a definable continuation test under the local machine
rules implies its membership at launch, including every model-valued
response. No full clock order or nonstandard history coding is assumed. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {a : Data vmax}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

theorem numCore (b : Local M o a d) (n : N) (t : Bool)
    (copy : t = true → ∀ H, Safe M o H d (wrap a d (a.num n false))) :
    Safe M o G d (wrap a d (a.num n t)) := by
  apply install b.faces
  refine ⟨fun _ _ _ p => (b.iterators.num _ _ _ _ _ p).elim,?_,?_⟩
  · intro f v k post
    apply b.iterators.numCall
    apply post
    apply install b.faces
    refine ⟨fun _ _ _ p => (b.iterators.iter _ _ _ _ _ p).elim,?_,
      fun _ _ _ _ _ => b.iterators.iterOpen _ _ _⟩
    exact fun x u l next => b.iterators.iterCall _ _ _ _ (loops b n G f x v u l next)
  · exact fun _ _ _ _ post => b.iterators.numOpen _ _ _ (fun h => post _ (copy h _))

theorem numeral (b : Local M o a d) (n : N) (t : Bool) :
    Safe M o G d (wrap a d (a.num n t)) :=
  numCore b n t (fun _ _ => numCore b n false (by intro h; contradiction))

def Root (M : Henkin (vmax+3)) (o : Ops vmax) (G : Store vmax) :=
  ∀ u, Selected M G 0 .zero u ↔ Ground o u

theorem rootStore (v : Visible M o) : ∃ G, Root M o G := by
  obtain ⟨X,w⟩ := Test.comprehension (by change 1 < vmax+3; omega) (visibleGround v)
  obtain ⟨G,t⟩ := fillAll M (by omega) (Bridge.cons X (fun _ => 0))
  exact ⟨G,fun u => (t .zero (0 : Hue vmax) u).trans (w u)⟩

theorem observe (b : Local M o a d) (w : Root M o G) (p : Safe M o G d f) (k : N) :
    Done o .observe f k := by
  apply b.outside.observe
  intro u h
  rcases (w u).mp ((inspect b.faces p).atom _ _ _ h) with t|⟨g,t,m⟩
  · exact Or.inl t
  · exact Or.inr ⟨g,t,m f k⟩

theorem dot (b : Local M o a d) (w : Root M o G) : Safe M o G d (wrap a d a.dot) := by
  apply install b.faces
  refine ⟨?_,?_,fun _ _ _ _ _ => b.outside.dotOpen _⟩
  · intro c i u p
    obtain ⟨rfl,e,v⟩ := b.outside.dot _ _ _ p
    exact transfer ((w _).mpr (Or.inl v)) (Equal.symm (by omega) e) (Equal.refl (by omega) _)
  · intro f p k post
    apply b.outside.dotCall
    apply post
    apply tagSafe b.faces
    apply (w _).mpr
    refine Or.inr ⟨f,b.outside.gate _,?_⟩
    intro x j
    exact b.outside.ask _ _ _ (fun n =>
      (inspect b.faces p).2.1 _ (numeral b n true) _ (fun _ h => observe b w h j))

theorem launch (b : Local M o a d) (k : N) : Done o .launch a.dot k := by
  obtain ⟨G,w⟩ := rootStore b.visible
  have p : Pool M o G d a.nil := fun y h => (b.builders.nil y h).elim
  exact b.outside.launch _ fun n => builds b n G _ a.dot
    (poolCons b p (dot b w)) _ (fun _ v => observe b w v k)

end Aperture.Names.Mixed.Height
