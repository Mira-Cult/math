import ArithmeticCalculus.Support
import ArithmeticCalculus.Scope

/-! Compiler-facing source admission. The proof syntax is original
Z3Source syntax: these are checked records and total wrappers,
not a new proof system, proof oracle, or ordinal-clock interface. -/

namespace ArithmeticCalculus

abbrev SortTy := Z3Source.SortTy
abbrev Ctx := Z3Source.Ctx
abbrev NumTm := Z3Source.NumTm
abbrev Tm := Z3Source.Tm
abbrev Fm := Z3Source.Fm
abbrev PAAxiom := Z3Source.PAAxiom
abbrev Seq := Z3Source.Seq
abbrev Site := Z3Source.Site
abbrev Pf := Z3Source.Pf
abbrev infer := Z3Source.infer
abbrev compFormula := Z3Source.compFormula
abbrev specFormula := Z3Source.specFormula
abbrev extFormula := Z3Source.extFormula
abbrev indFormula := Z3Source.indFormula

namespace SortTy
export Z3Source.SortTy (nat set real cls ofLevel level_ofLevel level_injective)
abbrev level (s : SortTy) := Z3Source.SortTy.level s
end SortTy
namespace Ctx
export Z3Source.Ctx (empty z1 z2 z3)
abbrev allows (ctx : Ctx) (s : SortTy) := Z3Source.Ctx.allows ctx s
abbrev depth (ctx : Ctx) (s : SortTy) := Z3Source.Ctx.depth ctx s
abbrev push (ctx : Ctx) (s : SortTy) := Z3Source.Ctx.push ctx s
abbrev embedNext (ctx : Ctx) := Z3Source.Ctx.embedNext ctx
end Ctx
namespace NumTm
export Z3Source.NumTm (var zero succ add mul numeral)
abbrev wf (ctx : Ctx) (t : NumTm) := Z3Source.NumTm.wf ctx t
abbrev lift (k : Nat) (t : NumTm) := Z3Source.NumTm.lift k t
abbrev subst (k : Nat) (w t : NumTm) := Z3Source.NumTm.subst k w t
end NumTm
namespace Tm
export Z3Source.Tm (num setVar var0 var)
abbrev ty (t : Tm) := Z3Source.Tm.ty t
abbrev wf (ctx : Ctx) (t : Tm) := Z3Source.Tm.wf ctx t
abbrev has (ctx : Ctx) (s : SortTy) (t : Tm) := Z3Source.Tm.has ctx s t
abbrev lift (s : SortTy) (k : Nat) (t : Tm) := Z3Source.Tm.lift s k t
abbrev subst (s : SortTy) (k : Nat) (w t : Tm) := Z3Source.Tm.subst s k w t
end Tm
namespace Fm
export Z3Source.Fm (bot eq mem neg imp and or all ex iff truth eqN memN memR)
abbrev wf (ctx : Ctx) (f : Fm) := Z3Source.Fm.wf ctx f
abbrev lift (s : SortTy) (k : Nat) (f : Fm) := Z3Source.Fm.lift s k f
abbrev subst (s : SortTy) (k : Nat) (w : Tm) (f : Fm) := Z3Source.Fm.subst s k w f
abbrev substSucc (f : Fm) := Z3Source.Fm.substSucc f
end Fm
namespace PAAxiom
export Z3Source.PAAxiom (succNeZero succInj addZero addSucc mulZero mulSucc)
abbrev formula (a : PAAxiom) := Z3Source.PAAxiom.formula a
end PAAxiom
namespace Seq
export Z3Source.Seq (mk ant suc)
abbrev wf (ctx : Ctx) (q : Seq) := Z3Source.Seq.wf ctx q
abbrev lift (s : SortTy) (k : Nat) (q : Seq) := Z3Source.Seq.lift s k q
end Seq
namespace Pf
export Z3Source.Pf (id botL wkL wkR ctrL ctrR unfocusL unfocusR cut negL negR impL impR andL1
  andL2 andR orL orR1 orR2 allL allR exR exL comp ext ind eqRefl eqSubst pa
  wkManyL wkManyR wkAxiom letSet iffElimR)
end Pf
namespace Support
export Z3Source.Support (slots term formula formulas side proof level inferOmega sameCheck above
  liftCheck finiteSupport)
end Support
namespace Scope
export Z3Source.OpenWf (checked subst lift)
end Scope

/-- A checked original derivation in a supplied static context. -/
structure Admission (ctx : Ctx) where
  proof : Pf
  conclusion : Seq
  checked : infer ctx proof = some conclusion

/-- Executable total admission: an ill-formed original proof returns none. -/
def admit (ctx : Ctx) (p : Pf) : Option (Admission ctx) :=
  match h : infer ctx p with
  | none => none
  | some q => some ⟨p, q, h⟩

theorem admit_conclusion (ctx : Ctx) (p : Pf) :
    (admit ctx p).map Admission.conclusion = infer ctx p := by
  unfold admit
  split <;> simp_all

theorem admit_rejects {ctx : Ctx} {p : Pf} (h : infer ctx p = none) :
    admit ctx p = none := by
  unfold admit
  split <;> simp_all

theorem admit_retains {ctx : Ctx} {p : Pf} {a : Admission ctx}
    (h : admit ctx p = some a) : a.proof = p := by
  unfold admit at h
  split at h
  · contradiction
  · injection h with e
    exact congrArg Admission.proof e.symm

theorem Admission.wf {ctx : Ctx} (a : Admission ctx) :
    a.conclusion.wf ctx = true :=
  Z3Source.OpenWf.checked a.checked

/-- Static order inclusion does not change the source proof or sequent. -/
def Admission.embedNext {ctx : Ctx} (a : Admission ctx) : Admission ctx.embedNext :=
  ⟨a.proof, a.conclusion, Z3Source.infer_embedNext a.checked⟩

/-- The existing executable finite-support level is calculated from syntax alone. -/
abbrev supportLevel := Z3Source.Support.level
abbrev uniformCheck := Z3Source.Support.inferOmega

def admitOmega (p : Pf) : Option (Admission (Ctx.empty (supportLevel p))) :=
  admit _ p

theorem uniform_admission_iff (p : Pf) (q : Seq) :
    uniformCheck p = some q ↔ ∃ k, infer (Ctx.empty k) p = some q :=
  Z3Source.Support.finiteSupport p q

theorem uniform_stabilizes (p : Pf) (k : Nat) (h : supportLevel p ≤ k) :
    infer (Ctx.empty k) p = uniformCheck p :=
  Z3Source.Support.above p k h

/-- A genuinely admitted closed proof, ready to pass to a compiler whose
    input is the original `infer (Ctx.empty n) p = some ⟨[], [a]⟩`. -/
structure ClosedDerivation (n : Nat) (a : Fm) where
  proof : Pf
  checked : infer (Ctx.empty n) proof = some ⟨[], [a]⟩

def admitClosed (n : Nat) (p : Pf) (a : Fm) : Option (ClosedDerivation n a) :=
  if h : infer (Ctx.empty n) p = some ⟨[], [a]⟩ then some ⟨p, h⟩ else none

theorem admitClosed_exact (n : Nat) (p : Pf) (a : Fm) :
    (admitClosed n p a).isSome = true ↔ infer (Ctx.empty n) p = some ⟨[], [a]⟩ := by
  unfold admitClosed
  split <;> simp_all

theorem admitClosed_retains {n : Nat} {p : Pf} {a : Fm} {d : ClosedDerivation n a}
    (h : admitClosed n p a = some d) : d.proof = p := by
  unfold admitClosed at h
  split at h
  · injection h with e
    exact congrArg ClosedDerivation.proof e.symm
  · contradiction

theorem ClosedDerivation.wf {n : Nat} {a : Fm} (d : ClosedDerivation n a) :
    a.wf (Ctx.empty n) = true := by
  have h := Z3Source.OpenWf.checked d.checked
  simpa [Z3Source.Seq.wf] using h

def ClosedDerivation.embedAbove {n k : Nat} {a : Fm} (d : ClosedDerivation n a)
    (h : n ≤ k) : ClosedDerivation k a :=
  ⟨d.proof, Z3Source.Support.liftCheck d.checked h⟩

def ClosedDerivation.admission {n : Nat} {a : Fm} (d : ClosedDerivation n a) :
    Admission (Ctx.empty n) :=
  ⟨d.proof, ⟨[], [a]⟩, d.checked⟩

end ArithmeticCalculus
