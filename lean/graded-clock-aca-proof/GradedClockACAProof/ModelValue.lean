import GradedClockACAProof.ModelLayers

/-! Semantic value interpretation, read uniformly from the actual
finite banks. The quantifier at a closed ordinary binder ranges over
every named predicate of the saturated diagram. Each arithmetic
relation has such a name by namedFiber. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelValue
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.Context L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec.PA (Term)
open Layers ModelLogical ModelLayers

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def Good (T : M → M → Prop) (P : M → Prop) (op x : M) : Prop :=
  ∀ k, (∀ y,P y → T y k) → T x (consN op k)

def End (T : M → M → Prop) (v : M) : Prop :=
  v = lit (Graded.Code.box .endMark) ∨
    ∃ f, v = pairN (pairN (lit 2) f) Z ∧ ∀ x k,T x (put 10 f k)

def Sees (P : M → Prop) (i v : M) : Prop :=
  ∀ t,G v = S (pairN Z (pairN i t)) → P t

def Value (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat) :
    (Nat → Nat) → Form → M → M → Prop
  | _,.out,x,r => Sees (End T) r x
  | U,.slot i,x,_ => Sees (B (U i)) (lit i) x
  | U,.arr a b,f,r => ∀ x, Value B T n d U a x r →
      Good T (fun y=>Value B T n d U b y r) (pairN (lit 3) f) x
  | _,.closed a,f,r => ∀ Y,Good T (fun y=> Value B T n d (fun _=>Y) a y (S r))
      (lit (Graded.Code.instr .opening)) f
  | _,.fold a,f,r => ∃ t,at2 (Fold.certificatePR n d)
      (pairN r (pairN (lit (formEncode a)) f)) t = O

omit [Aperture.PRA.Model M] in
theorem goodCongr {T T' : M → M → Prop} {P P' : M → Prop} (op x : M)
    (h : ∀ x k,T x k ↔ T' x k) (e : ∀ y,P y ↔ P' y) :
    Good T P op x ↔ Good T' P' op x := by
  unfold Good
  simp only [h,e]

omit [Aperture.PRA.Model M] in
theorem endCongr {T T' : M → M → Prop} (x : M) (h : ∀ x k,T x k ↔ T' x k) :
    End T x ↔ End T' x := by simp only [End,h]

omit [Aperture.PRA.Model M] in
theorem seesCongr {P P' : M → Prop} (i x : M) (h : ∀ y,P y ↔ P' y) :
    Sees P i x ↔ Sees P' i x := by simp only [Sees,h]

omit [Aperture.PRA.Model M] in
theorem contGood (B : Nat → M → Prop) (T Q : Relation 2) (op x r : M) :
    Continue B T Q op x r ↔ Good (Rel B T) (fun y=>Rel B Q y r) op x := Iff.rfl

theorem outRead (B : Nat → M → Prop) (n d : Nat) (s : Stage) (U : Nat → Nat) (x r : M) :
    Rel B (value n d s U .out) x r ↔ Sees (End (Rel B s.T)) r x := by
  unfold Rel value
  rw [ModelLogical.sees]
  simp only [Equations.proj]
  exact forall_congr' fun y=>imp_congr Iff.rfl (ModelLogical.ends B s.T y)

theorem slotRead (B : Nat → M → Prop) (n d : Nat) (s : Stage) (U : Nat → Nat) (i : Nat) (x r : M) :
    Rel B (value n d s U (.slot i)) x r ↔ Sees (B (U i)) (lit i) x := by
  unfold Rel value
  rw [ModelLogical.sees]
  simp only [Equations.proj,constE,Logical.slot,modelHolds]
  rfl

/-- A set-variable substitution at a newly introduced payload leaves
the actual input table unchanged. Nested binders do not capture it. -/
theorem payload {B : Nat → M → Prop} (n d : Nat) (s : Stage) (Y : Nat) (a : Form) (x r : M) :
    Rel (fun Z=>B (if Z=s.I+1 then Y else Z)) (value n d s (fun _=>s.I+1) a) x r ↔
      Rel B (value n d s (fun _=>Y) a) x r := by
  let C := fun Z=>B (if Z=s.I+1 then Y else Z)
  have T : ∀ x k,Rel C s.T x k ↔ Rel B s.T x k := by
    intro x k
    apply modelAgree
    intro X h v
    have e := s.onlyInput X h
    subst X
    simp [C]
  induction a generalizing x r with
  | out =>
    rw [outRead,outRead]
    exact seesCongr _ _ (fun y=>endCongr y T)
  | slot i =>
    rw [slotRead,slotRead]
    simp
  | arr a b ih jh =>
    rw [value,value,ModelLogical.arrow,ModelLogical.arrow]
    apply forall_congr'
    intro y
    exact imp_congr (ih y r) ((contGood C _ _ _ _ _).trans
      ((goodCongr _ _ T (fun z=>jh z r)).trans (contGood B _ _ _ _ _).symm))
  | closed a =>
    change C s.I (eval (lookup s.prev a) (args2 x r)) ↔ _
    simp [C,value,Rel,modelHolds]
  | fold a =>
    exact (ModelLogical.certified C n d a x r).trans (ModelLogical.certified B n d a x r).symm

variable (Dg : SetDiagram Pi11CA0.Extra)
local notation "Db" => Dg.toLogicalDiagram
local notation "N" => Number Db
local notation "B" => predicateAssignment Db

/-- All inherited T rows read the very same actual cone predicate. -/
theorem inheritedT (n d H j : Nat) (ht : ∀ l ∈ tower n d H j,Dg.Has l.setup) (x k : N) :
    letI := numberOps Db
    Rel B (level n d H j).T x k ↔ Rel B (ConeForm.T (boardNextPR n d) H) x k := by
  letI := numberOps Db
  letI := numberModel Db
  let ts : Fin 2 → Term := args2 (representative Db x) (representative Db k)
  have te : (fun i=>mkNumber Db (ts i)) = args2 x k := by
    funext i
    exact Fin.cases (representativeExact Db x) (fun j=>Fin.cases
      (representativeExact Db k) (fun j=>Fin.elim0 j) j) i
  let P := (level n d H j).T.compile ts
  let Q := (ConeForm.T (boardNextPR n d) H).compile ts
  let Γ := (tower n d H j).map Pi11CA0.Tests.Layer.setup
  have r : Dg.Has P ↔ Dg.Has Q := by
    constructor
    · intro hP
      let Δ := Γ++[P]
      have h : ∀ l ∈ tower n d H j,D Pi11CA0.Extra Δ l.setup :=
        fun l hl=>hyp (List.mem_append_left _ (List.mem_map.mpr ⟨l,hl,rfl⟩))
      apply Dg.toLogicalDiagram.apply ((read_T n d H j ts h).mp (hyp (by simp [Δ,P]))) _
      intro p hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨l,hl,rfl⟩:=List.mem_map.mp h
        exact ht l hl
      · rw [List.mem_singleton.mp h]; exact hP
    · intro hq
      let Δ := Γ++[Q]
      have h : ∀ l ∈ tower n d H j,D Pi11CA0.Extra Δ l.setup :=
        fun l hl=>hyp (List.mem_append_left _ (List.mem_map.mpr ⟨l,hl,rfl⟩))
      apply Dg.toLogicalDiagram.apply ((read_T n d H j ts h).mpr (hyp (by simp [Δ,Q]))) _
      intro p hp
      rcases List.mem_append.mp hp with h|h
      · obtain ⟨l,hl,rfl⟩:=List.mem_map.mp h
        exact ht l hl
      · rw [List.mem_singleton.mp h]; exact hq
  have e := relationTruth Db (ZValue Db).symm (fun t=>(succValue Db t).symm) (level n d H j).T ts
  have f := relationTruth Db (ZValue Db).symm (fun t=>(succValue Db t).symm) (ConeForm.T (boardNextPR n d) H) ts
  rw [te] at e f
  exact e.symm.trans (r.trans f)

/-- The logical interpretation has an arithmetic presentation for
every bounded template, even when its arguments are nonstandard. -/
theorem valueRead (n d H : Nat) (a : Form) (i z : Nat) (U : Nat → Nat)
    (ok : a.check i (max d 2) z) (ht : ∀ l ∈ tower n d H i,Dg.Has l.setup) (x r : N) :
    letI := numberOps Db
    Rel B (value n d (level n d H i) U a) x r ↔
      Value B (Rel B (ConeForm.T (boardNextPR n d) H)) n d U a x r := by
  letI := numberOps Db
  letI := numberModel Db
  induction a generalizing i z U x r with
  | out =>
    rw [outRead,Value]
    exact seesCongr _ _ (fun y=>endCongr y (inheritedT Dg n d H i ht))
  | slot j =>
    exact slotRead _ _ _ _ _ _ _ _
  | arr a b ih jh =>
    obtain ⟨fit,lev,height⟩ := Form.checked.mp ok
    simp only [Form.fits,Bool.and_eq_true] at fit
    simp only [Form.level,Form.heightCode] at lev height
    have ha : a.check i (max d 2) z := Form.checked.mpr ⟨fit.1,by omega,by omega⟩
    have hb : b.check i (max d 2) z := Form.checked.mpr ⟨fit.2,by omega,by omega⟩
    rw [value,ModelLogical.arrow,Value]
    apply forall_congr'
    intro y
    exact imp_congr (ih i z U ha ht y r) ((contGood _ _ _ _ _ _).trans
      (goodCongr _ _ (inheritedT Dg n d H i ht) (fun w=>jh i z U hb ht w r)))
  | fold a =>
    exact ModelLogical.certified _ _ _ _ _ _
  | closed a ih =>
    obtain ⟨fit,lev,height⟩ := Form.checked.mp ok
    simp only [Form.level,Form.heightCode] at lev height
    cases i with
    | zero => omega
    | succ i =>
      have hbody : a ∈ bodies d i := admitted.mpr ⟨fit,by omega,by omega⟩
      have ha : a.check i (max d 2) 1 := Form.checked.mpr ⟨fit,by omega,by omega⟩
      let s := level n d H i
      have hprev : ∀ l ∈ tower n d H i,Dg.Has l.setup :=
        fun l h=>ht l (by simp [tower,h])
      have setup : Dg.Has (bank n d i s).setup := ht _ (by simp [tower,s])
      change Rel B (value n d (advance n d i s) (fun _=>0) (.closed a)) x r ↔ _
      rw [rowModel Dg n d i s a hbody setup x r,Value]
      apply forall_congr'
      intro Y
      apply (contGood _ _ _ _ _ _).trans
      apply goodCongr
      · intro y k
        exact (TPayload Dg s Y (args2 y k)).trans (inheritedT Dg n d H i hprev y k)
      · intro y
        exact (payload n d s Y a y (S r)).trans (ih i 1 (fun _=>Y) ha hprev y (S r))

/-- Every semantic operand predicate at a fixed model age is one of
the available set payloads. The witness is the original comprehension
schema, with the actual arithmetic value formula. -/
theorem namedValue (n d H : Nat) (a : Form) (i z : Nat) (U : Nat → Nat)
    (ok : a.check i (max d 2) z) (ht : ∀ l ∈ tower n d H i,Dg.Has l.setup) (r : N) :
    letI := numberOps Db
    ∃ Y,∀ x,B Y x ↔ Value B (Rel B (ConeForm.T (boardNextPR n d) H)) n d U a x r := by
  letI := numberOps Db
  letI := numberModel Db
  obtain ⟨Y,hy⟩ := namedFiber Dg (value n d (level n d H i) U a) (fun _=>r)
  refine ⟨Y,fun x=>?_⟩
  have e : (Fin.cases x (fun _ : Fin 1=>r)) = args2 x r := by
    funext j
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) j
  have v := hy x
  rw [e] at v
  exact v.trans (valueRead Dg n d H a i z U ok ht x r)

#print axioms valueRead
#print axioms namedValue
end Aperture.Graded.Port.Numerical.ModelValue
