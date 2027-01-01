import ArithmeticHenkin.Saturation
import L2Logic.ArithSetRename

/-! Extend numerical Henkin saturation with witnesses for existential
set formulas having an arithmetic matrix. This is the exact extra
quantifier strength needed to read arithmetic comprehension and
one-set opening tests in a term diagram. -/
set_option autoImplicit false
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.CodedOmega PALogic.PAControls
open L2Logic.ACA0.Context

theorem arithSetInverse (p : Form) (X Y : Nat) (a : IsArith p)
    (fresh : Y ∉ p.freeSetVars) : (p.subst1 X Y).subst1 Y X = p := by
  induction p with
  | eq t u | lt t u => rfl
  | mem t z =>
    have ne : Y ≠ z := by simpa [Form.freeSetVars] using fresh
    by_cases e : z = X
    · subst z
      simp [Form.subst1]
    · simp [Form.subst1,e,Ne.symm ne]
  | imp p q ih jh =>
    simp only [Form.freeSetVars,List.mem_append,not_or] at fresh
    rw [Form.subst1,Form.subst1,ih a.1 fresh.1,jh a.2 fresh.2]
  | neg p ih => exact congrArg Form.neg (ih a fresh)
  | all0 x p ih => exact congrArg (Form.all0 x) (ih a fresh)
  | all1 x p ih => exact False.elim a

theorem arithSubstSet (p : Form) (X Y : Nat) (a : IsArith p) :
    IsArith (p.subst1 X Y) := by
  induction p <;> simp_all [Form.subst1,IsArith]

theorem arithSetRemoved (p : Form) (X Y : Nat) (a : IsArith p)
    (ne : X ≠ Y) : X ∉ (p.subst1 X Y).freeSetVars := by
  induction p with
  | eq t u | lt t u => simp [Form.subst1,Form.freeSetVars]
  | mem t z =>
    by_cases e : z = X
    · simp [Form.subst1,Form.freeSetVars,e,ne]
    · simp [Form.subst1,Form.freeSetVars,e,Ne.symm e]
  | imp p q ih jh => simp [Form.subst1,Form.freeSetVars,ih a.1,jh a.2]
  | neg p ih => exact ih a
  | all0 x p ih => exact ih a
  | all1 x p ih => exact False.elim a

variable {T : Form → Prop}

theorem setWitnessCons {Γ : List Form} {X Y : Nat} {p : Form}
    (h : Cons T Γ) (n : D T Γ (.neg (.all1 X p)))
    (a : IsArith p) (fresh : Y ∉ p.freeSetVars) (ne : X ≠ Y)
    (fΓ : ∀ q ∈ Γ,Y ∉ q.freeSetVars) :
    Cons T (Γ++[.neg (p.subst1 X Y)]) := by
  intro bad
  have g := gen1 (fromDeny bad) fΓ
  have rule : D T [] (.imp (.all1 Y (p.subst1 X Y)) (.all1 X p)) := by
    -- Introduce X on the theorem (not the ambient context).
    have premise : D T [.all1 Y (p.subst1 X Y)] (.all1 Y (p.subst1 X Y)) := hyp (by simp)
    have r := all1Elim premise X (arithSafeSet _ _ _ (arithSubstSet p X Y a))
    rw [arithSetInverse p X Y a fresh] at r
    have scope : X ∉ (.all1 Y (p.subst1 X Y) : Form).freeSetVars := by
      simp [Form.freeSetVars,arithSetRemoved p X Y a ne]
    have q : D T [.all1 Y (p.subst1 X Y)] (.all1 X p) :=
      gen1 r (by intro q hq; rw [List.mem_singleton.mp hq]; exact scope)
    exact introImp (Γ:=[]) q
  exact h (contradiction (mp (weaken rule (by simp)) g) n)

def setNames (Γ : List Form) (X : Nat) (p : Form) : List Nat :=
  X :: (p.freeSetVars ++ Γ.flatMap Form.freeSetVars)

def setWitnessName (Γ : List Form) (X : Nat) (p : Form) : Nat :=
  freshVar (setNames Γ X p)

theorem setWitnessFacts (Γ : List Form) (X : Nat) (p : Form) :
    let Y := setWitnessName Γ X p
    X ≠ Y ∧ Y ∉ p.freeSetVars ∧ ∀ q ∈ Γ,Y ∉ q.freeSetVars := by
  let Y := setWitnessName Γ X p
  have h : Y ∉ setNames Γ X p := freshVar_not_mem _
  refine ⟨?_,?_,?_⟩
  · intro e; apply h; exact List.mem_cons.mpr (.inl e.symm)
  · intro e; apply h; exact List.mem_cons.mpr (.inr (List.mem_append_left _ e))
  · intro q hq e; apply h
    exact List.mem_cons.mpr (.inr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨q,hq,e⟩)))

noncomputable def setExtend (T : Form → Prop) (Γ : List Form) (p : Form) : List Form := by
  classical
  exact match p with
  | .all1 X q =>
    if IsArith q ∧ ¬Cons T (Γ++[p]) then
      let Δ := Γ++[.neg p]
      Δ++[.neg (q.subst1 X (setWitnessName Δ X q))]
    else extend T Γ p
  | _ => extend T Γ p

theorem setExtendCons {Γ : List Form} (h : Cons T Γ) (p : Form) :
    Cons T (setExtend T Γ p) := by
  classical
  cases p with
  | all1 X q =>
    by_cases e : IsArith q ∧ ¬Cons T (Γ++[.all1 X q])
    · simp only [setExtend,e]
      let Δ := Γ++[.neg (.all1 X q)]
      have f := setWitnessFacts Δ X q
      exact setWitnessCons (consNeg h _ e.2) (hyp (by simp)) e.1 f.2.1 f.1 f.2.2
    · simpa only [setExtend,e,↓reduceIte] using extendCons h (.all1 X q)
  | _ => exact extendCons h _

/-- The arithmetic extension is never discarded. -/
theorem setExtendIncludes {Γ : List Form} {p q : Form}
    (h : q ∈ extend T Γ p) : q ∈ setExtend T Γ p := by
  classical
  cases p with
  | all1 X f =>
    by_cases e : IsArith f ∧ ¬Cons T (Γ++[.all1 X f])
    · simp only [setExtend,e]
      have n : ¬Cons T (Γ++[.all1 X f]) := e.2
      unfold extend at h
      simp only [n,↓reduceIte] at h
      exact List.mem_append_left _ h
    · simpa only [setExtend,e,↓reduceIte] using h
  | _ => exact h

structure SetDiagram (T : Form → Prop) extends LogicalDiagram T where
  arithCounter : ∀ {X p}, IsArith p → ¬Has (.all1 X p) →
    ∃ Y,X ≠ Y ∧ Y ∉ p.freeSetVars ∧ ¬Has (p.subst1 X Y)
  arithWitness : ∀ {X p}, IsArith p → Has (.ex1 X p) →
    ∃ Y,X ≠ Y ∧ Y ∉ p.freeSetVars ∧ Has (p.subst1 X Y)

structure SetSeed (T : Form → Prop) where
  context : List Form
  consistent : Cons T context

namespace SetSeed
variable (s : SetSeed T)

noncomputable def stage : Nat → List Form
  | 0 => s.context
  | n+1 => setExtend T (stage n) (schedule n)

theorem stageCons (n : Nat) : Cons T (s.stage n) := by
  induction n with
  | zero => exact s.consistent
  | succ n ih => exact setExtendCons ih _

theorem next (n : Nat) {p : Form} (h : p ∈ s.stage n) : p ∈ s.stage (n+1) :=
  setExtendIncludes (extendInclusion h)

theorem includeStage {n m : Nat} (h : n ≤ m) {p : Form} (hp : p ∈ s.stage n) :
    p ∈ s.stage m := by
  induction h with
  | refl => exact hp
  | step _ ih => exact s.next _ ih

def Has (p : Form) : Prop := ∃ n,D T (s.stage n) p

theorem hasProof {p : Form} (h : D T [] p) : s.Has p := ⟨0,weaken h (by simp)⟩
theorem hasHyp {p : Form} {n : Nat} (h : p ∈ s.stage n) : s.Has p := ⟨n,hyp h⟩
theorem hasMp {p q : Form} (h : s.Has (.imp p q)) (a : s.Has p) : s.Has q := by
  obtain ⟨n,d⟩ := h
  obtain ⟨m,e⟩ := a
  exact ⟨max n m,mp (weaken d (fun _ h=>s.includeStage (Nat.le_max_left n m) h))
    (weaken e (fun _ h=>s.includeStage (Nat.le_max_right n m) h))⟩
theorem hasClash {p : Form} (h : s.Has p) (a : s.Has (.neg p)) : False := by
  obtain ⟨n,d⟩ := h
  obtain ⟨m,e⟩ := a
  exact s.stageCons (max n m) (contradiction
    (weaken d (fun _ h=>s.includeStage (Nat.le_max_left n m) h))
    (weaken e (fun _ h=>s.includeStage (Nat.le_max_right n m) h)))
theorem hasDecide (p : Form) : s.Has p ∨ s.Has (.neg p) := by
  let n:=pair (formHeight p) (formCode p)
  have eq:schedule n=p:=scheduleSurj p
  have h:=extendDecide (T:=T) (s.stage n) (schedule n)
  rw [eq] at h
  rcases h with a|a
  · exact .inl (s.hasHyp (n:=n+1) (by
      change _∈setExtend T (s.stage n) (schedule n);rw [eq];exact setExtendIncludes a))
  · exact .inr (s.hasHyp (n:=n+1) (by
      change _∈setExtend T (s.stage n) (schedule n);rw [eq];exact setExtendIncludes a))
theorem hasNeg (p : Form) : s.Has (.neg p) ↔ ¬s.Has p :=
  ⟨fun n p=>s.hasClash p n,fun n=>(s.hasDecide p).resolve_left n⟩

theorem absentAll {x : Nat} {p : Form} (h : ¬s.Has (.all0 x p)) :
    ∃ y,x ≠ y ∧ y ∉ p.freeNumVars ∧ y ∉ boundNums p ∧ ¬s.Has (p.subst0 x (.var y)) := by
  classical
  let q:=Form.all0 x p
  let n:=pair (formHeight q) (formCode q)
  have e:schedule n=q:=scheduleSurj q
  let Γ:=s.stage n
  have ng:¬Cons T (Γ++[q]):=by
    intro con;apply h
    refine s.hasHyp (n:=n+1) ?_
    simp [stage,e,setExtend,extend,Γ,con,q]
  let Δ:=Γ++[.neg q]
  let y:=witnessName Δ x p
  have wf:=witnessFacts Δ x p
  refine ⟨y,wf.1,wf.2.1,wf.2.2.1,?_⟩
  apply (s.hasNeg _).mp
  apply s.hasHyp (n:=n+1)
  simp [stage,e,setExtend,extend,Γ,ng,q,Δ,y]

theorem hasWitness {x : Nat} {p : Form} (h : s.Has (.ex0 x p)) :
    ∃ y,x ≠ y ∧ y ∉ p.freeNumVars ∧ y ∉ boundNums p ∧ s.Has (p.subst0 x (.var y)) := by
  have e:¬s.Has (.all0 x (.neg p)):=(s.hasNeg _).mp h
  obtain ⟨y,xy,hy,hb,ne⟩:=s.absentAll e
  exact ⟨y,xy,hy,hb,(s.hasDecide _).resolve_right ne⟩

theorem absentSet {X : Nat} {p : Form} (a : IsArith p) (h : ¬s.Has (.all1 X p)) :
    ∃ Y,X ≠ Y ∧ Y ∉ p.freeSetVars ∧ ¬s.Has (p.subst1 X Y) := by
  classical
  let q:=Form.all1 X p
  let n:=pair (formHeight q) (formCode q)
  have e:schedule n=q:=scheduleSurj q
  let Γ:=s.stage n
  have ng:¬Cons T (Γ++[q]):=by
    intro con;apply h
    refine s.hasHyp (n:=n+1) ?_
    simp [stage,e,setExtend,extend,Γ,con,q]
  let Δ:=Γ++[.neg q]
  let Y:=setWitnessName Δ X p
  have wf:=setWitnessFacts Δ X p
  refine ⟨Y,wf.1,wf.2.1,?_⟩
  apply (s.hasNeg _).mp
  apply s.hasHyp (n:=n+1)
  simp [stage,e,setExtend,a,Γ,ng,q,Δ,Y]

theorem hasSetWitness {X : Nat} {p : Form} (a : IsArith p) (h : s.Has (.ex1 X p)) :
    ∃ Y,X ≠ Y ∧ Y ∉ p.freeSetVars ∧ s.Has (p.subst1 X Y) := by
  have e:¬s.Has (.all1 X (.neg p)):=(s.hasNeg _).mp h
  obtain ⟨Y,xy,hy,ne⟩:=s.absentSet (show IsArith (.neg p) from a) e
  exact ⟨Y,xy,hy,(s.hasDecide _).resolve_right ne⟩

noncomputable def diagram : SetDiagram T where
  Has := s.Has
  proof := s.hasProof
  mp := s.hasMp
  neg := s.hasNeg
  witness := s.hasWitness
  arithCounter := s.absentSet
  arithWitness := s.hasSetWitness

end SetSeed

theorem SetDiagram.allSetHas (Dg : SetDiagram T) {X : Nat} {p : Form} (a : IsArith p) :
    Dg.Has (.all1 X p) ↔ ∀ Y,Dg.Has (p.subst1 X Y) := by
  constructor
  · intro h Y
    exact Dg.toLogicalDiagram.apply (all1Elim (Γ:=[.all1 X p]) (hyp (by simp))
      Y (arithSafeSet _ _ _ a)) (by intro q hq; rw [List.mem_singleton.mp hq]; exact h)
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨Y,_,_,contra⟩ := Dg.arithCounter a bad
    exact contra (h Y)

#print axioms SetSeed.diagram
#print axioms SetDiagram.allSetHas
end L2Logic.ACA0.ArithmeticHenkin
