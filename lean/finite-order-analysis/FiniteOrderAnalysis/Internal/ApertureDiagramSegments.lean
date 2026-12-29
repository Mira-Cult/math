import FiniteOrderAnalysis.Internal.ApertureDiagramMixedPR

/-! Numeral segments in an arbitrary diagram. They are not lists
of standard Lean indices. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {Y : Type} {a : Y → Assign.Map}

theorem Atom.add {f g : Y → NumTm} (d : Atom a .nat f) (e : Atom a .nat g) :
    Atom a .nat (fun y => .add (f y) (g y)) := by
  obtain ⟨x,h⟩ := d.extract
  obtain ⟨z,w⟩ := e.extract
  refine ⟨.num (.add x z),rfl,fun y => ?_⟩
  simp only [Assign.tm,Assign.num,h,w,termOf]

theorem pa (M : Henkin k) (g : 2 ≤ k) (b : PAAxiom) {P : Prop} (h : Says M b.formula P) :
    P := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  have n : (Ctx.empty k).allows .nat = true := by
    simp only [Ctx.allows,l,SortTy.level,decide_eq_true_eq]; omega
  exact (h ⟨_,l,paFits n b⟩).mp ((M.laws l).pa n b)

theorem addZero (M : Henkin k) (g : 2 ≤ k) : ∀ n : NumTm, Equal M (.add n .zero) n := by
  apply pa M g .addZero
  apply Says.everyN
  intro n
  exact .same _

theorem addNext (M : Henkin k) (g : 2 ≤ k) :
    ∀ t n : NumTm, Equal M (.add t n.succ) (.succ (.add t n)) := by
  apply pa M g .addSucc
  apply Says.everyN
  intro t
  apply Says.everyN
  intro n
  change Says M (.eqN (.add (slot 0 n (t.lift 0)) n.succ)
    (.succ (.add (slot 0 n (t.lift 0)) n))) _
  rw [strip]; exact .same _

def Offset (M : Henkin k) (i t n : NumTm) :=
  Equal M n (.succ (.add t i))

theorem startOffset (M : Henkin k) (g : 2 ≤ k) (n : NumTm) : Offset M .zero n n.succ :=
  Equal.atNext g (Equal.symm g (addZero M g n))

theorem endOffset (M : Henkin k) (g : 2 ≤ k) (t n : NumTm) (e : Offset M .zero t n.succ) :
    Equal M n t :=
  Equal.trans g (Equal.before g e) (addZero M g t)

theorem offsetStep (M : Henkin k) (g : 2 ≤ k) (i t n : NumTm) :
    Offset M i.succ t n.succ ↔ Offset M i t n := by
  exact ⟨fun h => Equal.trans g (Equal.before g h) (addNext M g t i),
    fun h => Equal.atNext g (Equal.trans g h (Equal.symm g (addNext M g t i)))⟩

theorem Form.offset (M : Henkin k) (g : 2 ≤ k)
    {i t n : Y → NumTm} (u : Atom a .nat i) (z : Atom a .nat t) (v : Atom a .nat n) :
    Form M a (fun y => Offset M (i y) (t y) (n y)) := by
  have l : SortTy.nat.level < k := by change 0 < k; omega
  exact Form.eq M l v (.next (.add z u))

end Aperture.Names.Mixed
