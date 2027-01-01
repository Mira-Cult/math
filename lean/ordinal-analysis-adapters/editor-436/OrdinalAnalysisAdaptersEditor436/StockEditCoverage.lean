import OrdinalAnalysisAdaptersEditor436.StockEdits
import ArithmeticCalculus.LiteralCutObstruction
import OrdinalAnalysis.Capability.Reduction

/-! Every owed source cut is an actual checked occurrence. It can be
replaced by a larger equivalent derivation containing another cut.
This proves coverage of the existing bare edit predicate, not discharge
or descent. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace OrdinalAnalysisAdaptersEditor436.StockEdits
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Z3Source GuardedSequentEditor.Patch
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope scopedChild child)
open LaverNativeSourcePatch

private theorem splitNone {p : Pf} {n : Nat} (h : split p n = none) (c : Ctx) :
    scopedChild (c,p) n = none := by
  rcases n with _|_|n <;> cases p <;> simp [split] at h <;> rfl

/-- Converse of the existing extractLookup theorem. -/
theorem extractOfLookup {c d : Ctx} {p q : Pf} {a : Site}
    (h : lookupScope ⟨c,p⟩ a = some (d,q)) :
    ∃ fs, extractPath p a = some (fs,q) ∧ pathCtx c fs = d := by
  induction a generalizing c p with
  | nil =>
    have e : (c,p) = (d,q) := Option.some.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨[],rfl,rfl⟩
  | cons n a ih =>
    cases e : split p n with
    | none =>
      have f := splitNone e c
      change List.foldlM scopedChild (c,p) (n::a) = _ at h
      simp [List.foldlM,f] at h
    | some f =>
      obtain ⟨frame,r⟩ := f
      obtain ⟨pp,nn⟩ := split_sound e
      have step : scopedChild (c,p) n = some (childCtx c frame,r) := by
        rw [←pp,←nn]
        exact scopedFill c frame r
      have next : lookupScope ⟨childCtx c frame,r⟩ a = some (d,q) := by
        change List.foldlM scopedChild (c,p) (n::a) = _ at h
        rw [List.foldlM_cons,step] at h
        exact h
      obtain ⟨fs,hh,cc⟩ := ih next
      exact ⟨frame::fs,by simp [extractPath,e,hh],cc⟩

/-- Accepted authored proof paths preserve checked local premises without
depending on any physical-controller machinery. -/
private theorem frameChecked {c : Ctx} {f : Frame} {p : Pf} {s : Seq}
    (h : infer c (fill f p) = some s) : ∃ t, infer (childCtx c f) p = some t := by
  cases f <;> simp only [fill,infer,childCtx] at *
  all_goals
    repeat' first | contradiction | split at h
    exact ⟨_,by assumption⟩

theorem extractChecked {c : Ctx} {p q : Pf} {a : Site} {fs : List Frame} {s : Seq}
    (h : infer c p = some s) (e : extractPath p a = some (fs,q)) :
    ∃ t, infer (pathCtx c fs) q = some t := by
  rw [←(extract_sound e).1] at h
  clear e
  induction fs generalizing c s with
  | nil => exact ⟨s,h⟩
  | cons f fs ih =>
    obtain ⟨t,ht⟩ := frameChecked h
    exact ih ht


def wrap (p : Pf) : Pf := .cut .bot (.wkR .bot p) (.wkL .bot p)

theorem wrapAccepted {c : Ctx} {p : Pf} {s : Seq}
    (h : infer c p = some s) : infer c (wrap p) = some s := by
  simp [wrap,infer,h,Fm.wf]

theorem wrapChanged (p : Pf) : p ≠ wrap p := by
  intro e
  have h := congrArg sizeOf e
  simp [wrap] at h
  omega

theorem covers {k : Nat} (h : 1<k) : EveryOwedEdit (target h) (machine k) selected := by
  intro p x a i hx owed
  change x = .live i ∧ cutAt i a at owed
  obtain ⟨rfl,Γ,b,l,r,lookup⟩ := owed
  let old := Pf.cut b l r
  have look : lookupScope i.root a = some (Γ,old) := lookup
  obtain ⟨fs,ex,_⟩ := extractOfLookup look
  obtain ⟨s,oo⟩ := extractChecked i.ok ex
  let ed : Edit i a (wrap old) := ⟨fs,old,s,ex,oo,wrapAccepted oo⟩
  have different : i.root.original ≠ ed.after.root.original := by
    intro e
    have same : i.root = ed.after.root := by
      exact congrArg (Root.mk i.root.context) e
    have oldRoute := ed.beforeLookup
    rw [same,ed.afterLookup] at oldRoute
    exact wrapChanged old (Prod.mk.inj (Option.some.inj oldRoute)).2.symm
  exact ⟨ed.after,hx.1,rfl,different,wrap old,issued.mpr ⟨ed,rfl⟩⟩

/-- Literal source-cut obligation at an unchanged authored site. -/
def unresolved {k : Nat} (_before : Input k) (a : Site) (after : Input k) : Prop := cutAt after a

def measure {k : Nat} (i : Input k) : Nat :=
  Z3Source.LiteralCutObstruction.cutCount i.root.original

def badInput : Input 2 := ⟨by decide,⟨Ctx.z2,
  .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))⟩,
  rfl,⟨[.bot],[.bot]⟩,by decide⟩

def badAfter : Input 2 := ⟨by decide,⟨Ctx.z2,wrap badInput.root.original⟩,
  rfl,badInput.sequent,by decide⟩

theorem badSelected : selected badInput (.live badInput) [] badInput badAfter :=
  ⟨.start,rfl,by decide,wrap badInput.root.original,rfl⟩

theorem badOwed : (target (k:=2) (by decide)).owed (.live badInput) [] badInput :=
  ⟨rfl,Ctx.z2,.bot,.wkR .bot (.id .bot),.wkL .bot (.id .bot),rfl⟩

theorem badResidual : unresolved badInput [] badAfter :=
  ⟨Ctx.z2,.bot,.wkR .bot badInput.root.original,.wkL .bot badInput.root.original,rfl⟩

theorem badIncrease : measure badInput < measure badAfter := by decide

theorem notDischarge : ¬ OwedSiteDischarge (target (k:=2) (by decide))
    (machine 2) selected unresolved := by
  intro h
  exact h _ _ _ _ _ (scope 2 _ _ _ _ _ badSelected) badOwed badSelected badResidual

theorem notDecrease : ¬ OwedEditMeasureDecrease (target (k:=2) (by decide))
    (machine 2) selected measure (· < ·) := by
  intro h
  exact Nat.not_lt_of_ge (Nat.le_of_lt badIncrease)
    (h _ _ _ _ _ (scope 2 _ _ _ _ _ badSelected) badOwed badSelected)

theorem coverageStrictlyWeaker :
    EveryOwedEdit (target (k:=2) (by decide)) (machine 2) selected ∧
      ¬ OwedSiteDischarge (target (k:=2) (by decide)) (machine 2) selected unresolved ∧
      ¬ OwedEditMeasureDecrease (target (k:=2) (by decide)) (machine 2) selected measure (· < ·) :=
  ⟨covers (by decide),notDischarge,notDecrease⟩

#print axioms coverageStrictlyWeaker

#print axioms wrapAccepted
#print axioms extractOfLookup
#print axioms covers
end OrdinalAnalysisAdaptersEditor436.StockEdits
