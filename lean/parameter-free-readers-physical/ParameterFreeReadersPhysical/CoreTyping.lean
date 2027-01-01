import GradedClocks.ClosedOpening.Admission
import ParameterFreeReadersPhysical.Compiler
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def PoolMark.entry : PoolMark→Entry
  | .val _ a=>.val a
  | .port=>.port
  | .dead=>.dead

theorem PoolMark.entryRaise (p : PoolMark) : p.raise.entry=p.entry.raise := by cases p <;> rfl
theorem PoolMark.entryFreeze (p : PoolMark) : p.freeze.entry=p.entry.freeze := by
  cases p with | val i a=>cases a <;> rfl | _=>rfl

/-- A shared local type/mask certificate of both Church and CPS terms.
The phases differ only in draw versus port/end. A stored fold may
be read inside an active fold but no new flat value may be built
there. Specialization uses exactly the physical specialization mask. -/
def IR.checkedCore (churchPhase : Bool) (m n : Nat) (base : Bool) (ctx : List PoolMark) (ir : IR) : Prop :=
  GoalValid m n base ir.form ∧
  match ir with
  | .var i a=>∃ j, findMark (.val i a) ctx=some j
  | .lam i a t=>
      (!base || !ir.form.flat)=true ∧ GoalValid m n base a ∧
      t.checkedCore churchPhase m n base (.val i a::ctx)
  | .app f x=>
      (!base || !ir.form.flat)=true ∧
      f.checkedCore churchPhase m n base ctx ∧ x.checkedCore churchPhase m n base ctx ∧
      f.form=.arr x.form ir.form
  | .gen stored t=>
      base=false ∧
      t.checkedCore churchPhase m (n+1) stored (ctx.map (if stored then PoolMark.freeze else PoolMark.raise))
  | .spec t a=>
      (!base || !ir.form.flat)=true ∧ GoalValid m n base a ∧
      t.checkedCore churchPhase m n base ctx ∧ (∃ b, t.form.body=some b) ∧
      (!base || (t.form.flat && a.plain))=true
  | .draw=>churchPhase=true ∧ base=false
  | .port t=>churchPhase=false ∧ base=false ∧ t.form=.arr Form.numeral .out ∧
      t.checkedCore churchPhase m n base ctx ∧ ∃ j, findMark .port ctx=some j
  | .endMark=>churchPhase=false ∧ base=false ∧ ∃ j, findMark .port ctx=some j
  | .num _ | .recur .. | .prim ..=>False

theorem findMarkSlot {p : PoolMark} {ctx : List PoolMark} {i : Nat}
    (h : findMark p ctx=some i) : ctx[i]?=some p := by
  induction ctx generalizing i with
  | nil=>contradiction
  | cons x xs ih=>
    unfold findMark at h
    split at h
    · cases h; simp [*]
    · cases he : findMark p xs with
      | none=>simp [he] at h
      | some j=>
        simp [he] at h
        subst i
        exact ih he

theorem findMarkEntry {p : PoolMark} {ctx : List PoolMark} {i : Nat}
    (h : findMark p ctx=some i) : (ctx.map PoolMark.entry)[i]?=some p.entry := by
  simp [List.getElem?_map,findMarkSlot h]

#print axioms findMarkSlot

theorem findMarkSome {p : PoolMark} {ctx : List PoolMark} (h : p∈ctx) :
    ∃ j, findMark p ctx=some j := by
  induction ctx with
  | nil=>contradiction
  | cons a as ih=>
    by_cases e : p=a
    · exact ⟨0,by simp [findMark,e]⟩
    · obtain ⟨j,hj⟩:=ih (by
        cases List.mem_cons.mp h with | inl he=>contradiction | inr he=>exact he)
      exact ⟨j+1,by simp [findMark,e,hj,Ne.symm e]⟩

theorem findMarkMem {p : PoolMark} {ctx : List PoolMark} {j : Nat}
    (h : findMark p ctx=some j) : p∈ctx := List.mem_of_getElem? (findMarkSlot h)

theorem checkedGoal {ir : IR} {ch : Bool} {m n : Nat} {base : Bool} {ctx : List PoolMark}
    (h : ir.checkedCore ch m n base ctx) : GoalValid m n base ir.form := by cases ir <;> exact h.1

theorem checkedWeakening {ir : IR} {ch : Bool} {m n : Nat} {base : Bool} {ctx ctx' : List PoolMark}
    (h : ir.checkedCore ch m n base ctx) (hm : ∀ e∈ctx,e∈ctx') :
    ir.checkedCore ch m n base ctx' := by
  induction ir generalizing n base ctx ctx' with
  | var i a=>
    obtain ⟨j,hj⟩:=h.2
    exact ⟨h.1,findMarkSome (hm _ (findMarkMem hj))⟩
  | lam i a t ih=>
    exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2 (by
      intro e he
      cases List.mem_cons.mp he with
      | inl e=>exact List.mem_cons.mpr (Or.inl e)
      | inr e=>exact List.mem_cons_of_mem _ (hm _ e))⟩
  | app f x ihf ihx=>exact ⟨h.1,h.2.1,ihf h.2.2.1 hm,ihx h.2.2.2.1 hm,h.2.2.2.2⟩
  | gen s t ih=>
    exact ⟨h.1,h.2.1,ih h.2.2 (by
      intro e he
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
      exact List.mem_map.mpr ⟨x,hm _ hx,rfl⟩)⟩
  | spec t a ih=>exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2.1 hm,h.2.2.2.2⟩
  | draw=>exact h
  | port t ih=>
    obtain ⟨h1,h2,h3,h4,⟨j,hj⟩⟩:=h.2
    exact ⟨h.1,h1,h2,h3,ih h4 hm,findMarkSome (hm _ (findMarkMem hj))⟩
  | endMark=>
    obtain ⟨h1,h2,⟨j,hj⟩⟩:=h.2
    exact ⟨h.1,h1,h2,findMarkSome (hm _ (findMarkMem hj))⟩
  | num | recur | prim=>exact False.elim h.2

/-- A flat value under an active stored-fold mask is always a lookup,
never a freshly built computation. This justifies the direct old-
numeral opening clause in the actual CPS compiler. -/
theorem flatLookup {ir : IR} {ch : Bool} {m n : Nat} {ctx : List PoolMark}
    (h : ir.checkedCore ch m n true ctx) (hf : ir.form.flat) :
    ∃ i a, ir=.var i a := by
  cases ir with
  | var i a=>exact ⟨i,a,rfl⟩
  | lam | app | spec =>
    have hh:=h.2.1
    simp [hf] at hh
  | gen | draw | port | endMark=>exact False.elim (by have k:=h.2.1; have k':=h.2.2; contradiction)
  | num | recur | prim=>exact False.elim h.2

#print axioms checkedWeakening
#print axioms flatLookup

theorem FormPlainNonflat {a : Form} (h : a.plain) : !a.flat=true := by cases a <;> first | rfl | contradiction

theorem nonflatOfPlain {base : Bool} {a : Form} (h : base=true→a.plain) : (!base || !a.flat)=true := by
  cases base with | false=>rfl | true=>exact FormPlainNonflat (h rfl)


theorem bodyBounds {m n : Nat} {base : Bool} {f b : Form} (h : GoalValid m n base f)
    (e : f.body=some b) :
    b.fits 1 ∧ b.level≤m ∧ (f.flat=true→b.plain) := by
  cases f with
  | closed c =>
    cases e
    exact ⟨h.1,Nat.le_trans (Nat.le_succ _) h.2.1,by simp [Form.flat]⟩
  | fold c =>
    cases e
    have hc := (Bool.and_eq_true _ _).mp h.1
    exact ⟨hc.1,by rw [Form.plainLevel hc.2]; exact Nat.zero_le _,fun _=>hc.2⟩
  | _=>contradiction


variable {ch : Bool} {m n : Nat} {base : Bool} {ctx : List PoolMark}
theorem checkedVar {i : Nat} {a : Form} (ha : GoalValid m n base a) (hm : PoolMark.val i a∈ctx) :
    (IR.var i a).checkedCore ch m n base ctx := ⟨ha,findMarkSome hm⟩

theorem checkedLam {i : Nat} {a : Form} {t : IR}
    (ha : GoalValid m n base a)
    (ht : t.checkedCore ch m n base (.val i a::ctx))
    (hp : base=true→a.plain ∧ t.form.plain) :
    (IR.lam i a t).checkedCore ch m n base ctx :=
  ⟨ha.arr (checkedGoal ht) hp,by cases base <;> rfl,ha,ht⟩

theorem checkedApp {f x : IR} {a : Form}
    (hf : f.checkedCore ch m n base ctx) (hx : x.checkedCore ch m n base ctx)
    (he : f.form=.arr x.form a) : (IR.app f x).checkedCore ch m n base ctx := by
  have hh:=checkedGoal hf
  rw [he] at hh
  have hr : (IR.app f x).form=a := by simp [IR.form,he]
  refine ⟨hr ▸ hh.arrRight,?_,hf,hx,?_⟩
  · rw [hr]
    exact nonflatOfPlain (fun e=>by subst base; exact hh.arrPlain.2)
  · rw [hr]; exact he

theorem checkedGen {s : Bool} {t : IR}
    (ht : t.checkedCore ch m (n+1) s (ctx.map (if s then PoolMark.freeze else PoolMark.raise)))
    (hf : t.form.fits 1) (hl : s=false→t.form.level+1≤m) (hp : s=true→t.form.plain) :
    (IR.gen s t).checkedCore ch m n false ctx := by
  cases s with
  | false=>exact ⟨⟨hf,hl rfl,rfl⟩,rfl,ht⟩
  | true=>exact ⟨⟨(Bool.and_eq_true _ _).mpr ⟨hf,hp rfl⟩,Nat.zero_le _,rfl⟩,rfl,ht⟩

theorem checkedSpec {t : IR} {a b : Form}
    (ht : t.checkedCore ch m n base ctx) (ha : GoalValid m n base a)
    (eb : t.form.body=some b) (hm : (!base || (t.form.flat && a.plain))=true) :
    (IR.spec t a).checkedCore ch m n base ctx := by
  have hb:=bodyBounds (checkedGoal ht) eb
  have e : (IR.spec t a).form=Form.plug a b := by simp [IR.form,eb]
  have hp : base=true→(Form.plug a b).plain := by
    intro he
    rw [he] at hm
    have hh : t.form.flat ∧ a.plain := by simpa using hm
    exact Form.plugPlain hh.2 (hb.2.2 hh.1)
  refine ⟨?_,?_,ha,ht,⟨b,eb⟩,hm⟩
  · rw [e]
    refine ⟨Form.plugFits hb.1 ha.1,Form.plugLevel ha.2.1 hb.2.1,?_⟩
    cases base with
    | false=>rfl
    | true=>simp [hp rfl]
  · rw [e]; exact nonflatOfPlain hp

theorem checkedPort {f : IR}
    (hf : f.checkedCore false m n false ctx)
    (he : f.form=.arr Form.numeral .out)
    (hp : PoolMark.port∈ctx) : (IR.port f).checkedCore false m n false ctx :=
  ⟨⟨rfl,Nat.zero_le _,rfl⟩,rfl,rfl,he,hf,findMarkSome hp⟩

theorem checkedEnd (hp : PoolMark.port∈ctx) : (IR.endMark).checkedCore false m n false ctx :=
  ⟨⟨rfl,Nat.zero_le _,rfl⟩,rfl,rfl,findMarkSome hp⟩

#print axioms checkedApp
#print axioms checkedSpec
#print axioms checkedGen

end ParameterFreeReaders.PhysicalPlacement
