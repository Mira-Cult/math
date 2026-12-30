import OriginalSeedRecoder.Transport.ZeroNumeric
import OriginalSeedRecoder.Arithmetic.PRAEvery

/-! A slot certificate for substitution under mixed binders.
Only variables that have been declared as points require a numeric
value, and at a replaced point the actual argument is a literal. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (leOrLt)

variable {M : Type} [Ops M] [Model M]

def swapAt (d t i a j : M) := Rows.slot j d = O →
    (j <ₚ i ∧ Rows.slot j t = O) ∨
    (j = i ∧ literal a) ∨
    (i <ₚ j ∧ Rows.slot (P j) t = O)

def swGate (d t i a j : M) :=
  open BoolCode in
  either (no (Rows.slot j d))
    (either (both (lt j i) (Rows.slot j t))
      (either (both (BoolCode.test j i) (BoolCode.test a (number (data a))))
        (both (lt i j) (Rows.slot (P j) t))))

theorem swGate_iff (d t i a j : M) : swGate d t i a j = O ↔ swapAt d t i a j := by
  simp only [swGate,BoolCode.either_iff,BoolCode.no_iff,BoolCode.both_iff,BoolCode.lt_iff,
    BoolCode.test_iff,swapAt,literal]
  refine ⟨fun h e => h.resolve_left (fun n => n e),fun h => ?_⟩
  by_cases e : Rows.slot j d = O
  · exact .inr (h e)
  · exact .inl e

def swBody (u : M) := swGate (F (G u)) (F (G (G u))) (F (G (G (G u)))) (G (G (G (G u)))) (F u)
def swCode : PR 2 := one (swBody (.proj 0 : PR 1)) (pair (.proj 0) (.proj 1))
theorem swCodeE (j v : M) : at2 swCode j v = swBody (pairN j v) := by
  unfold at2 swCode;rw [oneE,pairE,Equations.proj,Equations.proj]
  change Tracks (pairN j v) (swBody (pairN j v)) (swBody _)
  unfold swBody swGate BoolCode.either BoolCode.no BoolCode.both BoolCode.lt BoolCode.test
    Rows.slot Exec.getAt data number O
  quote_model

def changeN (d t i a : M) := at2 (Rows.every swCode) (Rows.width d)
    (pairN d (pairN t (pairN i a)))
def Change (d t i a : M) := changeN d t i a = O

theorem changeIff {d t i a : M} : Change d t i a ↔ ∀ j, swapAt d t i a j := by
  simp only [Change,changeN,Rows.everyIff,swCodeE,swBody,fstPair,sndPair,swGate_iff]
  refine ⟨fun h j => ?_,fun h j _ => h j⟩
  rcases leOrLt (Rows.width d) j with e|e
  · intro q;rw [Rows.outside e] at q;exact False.elim (Equations.nz _ q.symm)
  · exact h _ e

theorem Change.up {d t i a : M} (h : Change d t i a) (b : M) :
    Change (consN b d) (consN b t) (S i) a := by
  rw [changeIff] at *
  intro j e
  rcases casesZS j with z|⟨k,z⟩
  · rw [z,Rows.slotZ] at e
    exact .inl ⟨by rw [z];exact leSucc (leZ _),by rw [z,Rows.slotZ];exact e⟩
  · rw [z,Rows.slotS] at e
    rw [z,Rows.slotS,predS]
    rcases h k e with ⟨l,q⟩|⟨f,q⟩|⟨l,q⟩
    · exact .inl ⟨leSucc l,q⟩
    · exact .inr (.inl ⟨congrArg S f,q⟩)
    · refine .inr (.inr ⟨leSucc l,?_⟩)
      have nz : k ≠ Z := by intro u;rw [u] at l;exact noSuccZ _ l
      rw [← pos nz,Rows.slotS];exact q

theorem Change.name (a : M) : Change (consN Z Z) Z Z a := by
  rw [changeIff]
  intro j e
  rcases casesZS j with z|⟨k,z⟩
  · rw [z,Rows.slotZ] at e;exact False.elim (Equations.nz _ e.symm)
  · rw [z,Rows.slotS,Rows.slotNil] at e;exact False.elim (Equations.nz _ e.symm)

theorem Change.point {a : M} (e : literal a) : Change (consN O Z) Z Z a := by
  rw [changeIff]
  intro j h
  rcases casesZS j with z|⟨k,z⟩
  · exact .inr (.inl ⟨z,e⟩)
  · rw [z,Rows.slotS,Rows.slotNil] at h;exact False.elim (Equations.nz _ h.symm)

theorem Change.var {d t i a j : M} (h : Change d t i a) (v : Rows.slot j d = O) :
    Numeric t (machine.replace j i a) := by
  rcases (changeIff.mp h) _ v with ⟨l,q⟩|⟨f,q⟩|⟨l,q⟩
  · rw [Printer.substLow _ l];exact numVar q
  · rw [f,Printer.substEq,q,Printer.shiftNum];exact numLit _ _
  · rw [Printer.substHigh _ l];exact numVar q

theorem Numeric.plug {d t x i a : M} (h : Numeric d x) (c : Change d t i a) :
    Numeric t (machine.plug x i a) := by
  let prop := fun (x e : M) =>
    Change (F e) (F (G e)) (F (G (G e))) (G (G (G e))) → Numeric (F e) x →
      Numeric (F (G e)) (machine.plug x (F (G (G e))) (G (G (G e))))
  have q : prop x (pairN d (pairN t (pairN i a))) := by
    refine byNodes prop ?_ (fun _ e => e) (fun _ e => e)
      (by cert_matrix) (by cert_matrix) ?_ ?_ _ _
    · unfold prop Change changeN Rows.width Numeric Printer.plug Printer.act;cert_matrix
    · intro e _ k;exact False.elim (notNumZ _ k)
    · intro u l r e il ir b n
      rcases (numTree _ _ _ _).mp n with f|⟨f,q⟩|⟨m,_,y,z⟩
      · rw [f,Printer.plugNum];exact numLit _ _
      · rw [f,Printer.plugV];exact b.var q
      · rw [Printer.plugNode _ (mathNZ m),mathAdvance m]
        exact numSmart m (il b y) (ir b z)
  simp only [prop,fstPair,sndPair] at q
  exact q c h

theorem Numeric.sumOf {d x y : M} (a : Numeric d x) (b : Numeric d y) : Numeric d (sum x y) :=
  numSmart (.inl rfl) a b
theorem Numeric.timesOf {d x y : M} (a : Numeric d x) (b : Numeric d y) : Numeric d (times x y) :=
  numSmart (.inr (.inl rfl)) a b
theorem Numeric.snOf {d x : M} (a : Numeric d x) : Numeric d (sn x) :=
  numSmart (.inr (.inr rfl)) a (numLit _ _)

#print axioms Numeric.plug
end Aperture.PRA.Finite.Expr
