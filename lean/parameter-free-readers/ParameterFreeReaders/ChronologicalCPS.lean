
import ParameterFreeReaders.NamedTypes

namespace ParameterFreeReaders

namespace Term

def rename (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | .num n => .num n
  | .lam t => .lam (rename (Ty.liftRen r) t)
  | .app f x => .app (rename r f) (rename r x)
  | .gen t => .gen (rename r t)
  | .spec t => .spec (rename r t)
  | .draw => .draw
  | .recur n z s => .recur (rename r n) (rename r z) (rename r s)
  | .prim c t u => .prim c (rename r t) (rename r u)

theorem rename_id (t : Term) : t.rename id=t := by
  induction t with
  | var | num | draw => rfl
  | lam t ih =>
    have e : Ty.liftRen id=id := by funext i; cases i <;> rfl
    simp [rename,e,ih]
  | app f x ihf ihx => simp [rename,ihf,ihx]
  | gen t ih => simp [rename,ih]
  | spec t ih => simp [rename,ih]
  | recur n z s ihn ihz ihs => simp [rename,ihn,ihz,ihs]
  | prim c t u iht ihu => simp [rename,iht,ihu]

def weaken (t : Term) : Term := t.rename Nat.succ

end Term

theorem Typed.renameTerm {Γ t a} (h : Typed Γ t a) (Δ : List Ty) (r : Nat → Nat)
    (hr : ∀ i b, Γ[i]?=some b → Δ[r i]?=some b) :
    Typed Δ (t.rename r) a := by
  induction h generalizing Δ r with
  | var lookup pf => exact .var (hr _ _ lookup) pf
  | num => exact .num
  | lam pf _ ih =>
    apply Typed.lam pf
    apply ih
    intro i b hb
    cases i with
    | zero => exact hb
    | succ i => exact hr i b hb
  | app _ _ ihf ihx => exact .app (ihf _ _ hr) (ihx _ _ hr)
  | @gen Γ a t hc _ ih =>
    apply Typed.gen hc
    apply ih
    intro i b hb
    rw [List.getElem?_map] at hb ⊢
    cases h : Γ[i]? with
    | none => simp [h] at hb
    | some a' =>
      simp [h] at hb
      subst b
      rw [hr i a' h]
      rfl
  | spec pf pr _ ih => exact .spec pf pr (ih _ _ hr)
  | draw => exact .draw
  | recur _ _ _ ihn ihz ihs => exact .recur (ihn _ _ hr) (ihz _ _ hr) (ihs _ _ hr)
  | prim _ _ iht ihu => exact .prim (iht _ _ hr) (ihu _ _ hr)

theorem Typed.weakenTerm {Γ t a} (h : Typed Γ t a) (b : Ty) :
    Typed (b::Γ) t.weaken a := h.renameTerm _ _ (fun _ _ h => h)

theorem Typed.closedInContext {t a} (h : Typed [] t a) (Γ : List Ty) :
    Typed Γ t a := by
  have hr := h.renameTerm Γ id (fun i b hb => by simp at hb)
  simpa [Term.rename_id] using hr

namespace CPS

/-- State and abort continuation type. The answer and numerical store
are represented by Nat. -/
def M (A : Ty) : Ty := .arr .nat (.arr (.arr A (.arr .nat .nat)) .nat)

def V : Ty → Ty
  | .nat => .nat
  | .var i => .var i
  | .arr a b => .arr (V a) (M (V b))
  | .all b => .all (M (V b))

theorem M_level (A : Ty) : (M A).level=A.level := by simp [M,Ty.level]

theorem V_level (A : Ty) : (V A).level=A.level := by
  induction A with
  | nat | var => rfl
  | arr a b ia ib => simp [V,Ty.level,M_level,ia,ib]
  | all b ih => simp [V,Ty.level,M_level,ih]

theorem M_closed {A : Ty} {n : Nat} (h : A.closedAt n) : (M A).closedAt n :=
  ⟨True.intro,⟨h,True.intro,True.intro⟩,True.intro⟩

theorem V_closed {A : Ty} {n : Nat} (h : A.closedAt n) : (V A).closedAt n := by
  induction A generalizing n with
  | nat | var => exact h
  | arr a b ia ib => exact ⟨ia h.1,M_closed (ib h.2)⟩
  | all b ih => exact M_closed (ih h)

theorem M_pf {A : Ty} (h : A.parameterFree) : (M A).parameterFree :=
  ⟨True.intro,⟨h,True.intro,True.intro⟩,True.intro⟩

theorem V_pf {A : Ty} (h : A.parameterFree) : (V A).parameterFree := by
  induction A with
  | nat | var => exact h
  | arr a b ia ib => exact ⟨ia h.1,M_pf (ib h.2)⟩
  | all b ih => exact ⟨M_closed (V_closed h.1),M_pf (ih h.2)⟩

theorem M_rename (A : Ty) (r : Nat → Nat) :
    (M A).rename r=M (A.rename r) := rfl

theorem V_rename (A : Ty) (r : Nat → Nat) :
    V (A.rename r)=(V A).rename r := by
  induction A generalizing r with
  | nat | var => rfl
  | arr a b ia ib => simp [V,Ty.rename,M_rename,ia,ib]
  | all b ih => simp [V,Ty.rename,M_rename,ih]

theorem M_subst (A : Ty) (r : Nat → Ty) :
    (M A).subst r=M (A.subst r) := rfl

theorem V_subst (A : Ty) (r : Nat → Ty) :
    V (A.subst r)=(V A).subst (fun i => V (r i)) := by
  induction A generalizing r with
  | nat | var => rfl
  | arr a b ia ib => simp [V,Ty.subst,M_subst,ia,ib]
  | all b ih =>
    simp only [Ty.subst,V,M_subst]
    congr 2
    rw [ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ j => exact V_rename (r j) Nat.succ

theorem V_instantiate (A B : Ty) :
    V (B.instantiate A)=(V B).instantiate (V A) := by
  unfold Ty.instantiate
  rw [V_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Return and sequencing, using actual de Bruijn variables. -/
def ret (v : Term) : Term :=
  .lam (.lam (.app (.app (.var 0) (v.rename (fun i => i+2))) (.var 1)))

def bind (x y : Term) : Term :=
  .lam (.lam (.app (.app (x.rename (fun i => i+2)) (.var 1))
    (.lam (.lam (.app (.app (y.rename (fun i => match i with | 0 => 1 | j+1 => j+4))
      (.var 0)) (.var 2))))))

def abort (i : Term) : Term := .lam (.lam (i.rename (fun j => j+2)))

theorem retTyped {Γ : List Ty} {v : Term} {A : Ty} (hv : Typed Γ v A) :
    Typed Γ (ret v) (M A) := by
  have ap := hv.parameterFree
  have kp : (Ty.arr A (.arr .nat .nat)).parameterFree := ⟨ap,True.intro,True.intro⟩
  apply Typed.lam (show Ty.nat.parameterFree from True.intro)
  apply Typed.lam kp
  exact .app (.app (.var rfl kp) (hv.renameTerm _ _ (fun _ _ h => h))) (.var rfl True.intro)

theorem abortTyped {Γ : List Ty} {i : Term} {A : Ty}
    (ha : A.parameterFree) (hi : Typed Γ i .nat) : Typed Γ (abort i) (M A) := by
  apply Typed.lam (show Ty.nat.parameterFree from True.intro)
  apply Typed.lam (show (Ty.arr A (.arr .nat .nat)).parameterFree from ⟨ha,True.intro,True.intro⟩)
  exact hi.renameTerm _ _ (fun _ _ h => h)

theorem bindTyped {Γ : List Ty} {x y : Term} {A B : Ty}
    (ha : A.parameterFree) (hb : B.parameterFree)
    (hx : Typed Γ x (M A)) (hy : Typed (A::Γ) y (M B)) :
    Typed Γ (bind x y) (M B) := by
  let K := Ty.arr B (.arr .nat .nat)
  have kp : K.parameterFree := ⟨hb,True.intro,True.intro⟩
  let Γs := K::Ty.nat::Γ
  let Γa := Ty.nat::A::Γs
  have hx' : Typed Γs (x.rename (fun i => i+2)) (M A) :=
    hx.renameTerm _ _ (fun _ _ h => h)
  have hy' : Typed Γa (y.rename (fun i => match i with | 0 => 1 | j+1 => j+4)) (M B) := by
    apply hy.renameTerm
    intro i b h
    cases i with
    | zero => exact h
    | succ i => exact h
  have cont : Typed Γs
      (.lam (.lam (.app (.app (y.rename (fun i => match i with | 0 => 1 | j+1 => j+4))
        (.var 0)) (.var 2))))
      (.arr A (.arr .nat .nat)) :=
    .lam ha (.lam True.intro (.app (.app hy' (.var rfl True.intro)) (.var rfl kp)))
  exact .lam True.intro (.lam kp (.app (.app hx' (.var rfl True.intro)) cont))

#print axioms V_level
#print axioms V_instantiate
#print axioms retTyped
#print axioms bindTyped

end CPS

end ParameterFreeReaders



namespace ParameterFreeReaders.CPS

theorem M_instantiate (A B : Ty) : (M B).instantiate A=M (B.instantiate A) := rfl

def stepTy (A : Ty) : Ty := .arr .nat (M (.arr A (M A)))

/-- The recursor's step sequences the previous computation, applies
the translated curried numerical step twice, and returns a computation
at the same accumulator type M(A). -/
def loopStep : Term :=
  .lam (.lam
    (bind (.var 0) (bind (.app (.var 3) (.var 2)) (.app (.var 0) (.var 1)))))

theorem loopStepTyped (A : Ty) (Γ : List Ty) (ha : A.parameterFree) :
    Typed (stepTy A::A::Ty.nat::Γ) loopStep (.arr .nat (.arr (M A) (M A))) := by
  have mp := M_pf ha
  have fp : (Ty.arr A (M A)).parameterFree := ⟨ha,mp⟩
  have sp : (stepTy A).parameterFree := ⟨True.intro,M_pf fp⟩
  let Γ' := M A::Ty.nat::stepTy A::A::Ty.nat::Γ
  let Γa := A::Γ'
  have hold : Typed Γ' (.var 0) (M A) := .var rfl mp
  have step : Typed Γa (.app (.var 3) (.var 2)) (M (.arr A (M A))) :=
    .app (.var rfl sp) (.var rfl True.intro)
  have applyStep : Typed (Ty.arr A (M A)::Γa) (.app (.var 0) (.var 1)) (M A) :=
    .app (.var rfl fp) (.var rfl ha)
  exact .lam True.intro (.lam mp (bindTyped ha ha hold (bindTyped fp ha step applyStep)))

/-- Syntax-directed chronological state-and-abort translation.
The supplied closed numerical service is the only special operation:
it handles an addressed oracle read. All other primitives retain
their original arithmetic computation, and evaluation is sequenced
left to right. -/
def translate (readCode : Nat) (service : Term) : Term → Term
  | .var i => ret (.var i)
  | .num n => ret (.num n)
  | .lam t => ret (.lam (translate readCode service t))
  | .app f x =>
    bind (translate readCode service f)
      (bind (translate readCode service x).weaken (.app (.var 1) (.var 0)))
  | .gen t => ret (.gen (translate readCode service t))
  | .spec t => bind (translate readCode service t) (.spec (.var 0))
  | .draw => ret .draw
  | .recur n z s =>
    bind (translate readCode service n)
      (bind (translate readCode service z).weaken
        (bind (translate readCode service s).weaken.weaken
          (.recur (.var 2) (ret (.var 1)) loopStep)))
  | .prim c t u =>
    bind (translate readCode service t)
      (bind (translate readCode service u).weaken
        (if c=readCode then .app service (.var 1) else ret (.prim c (.var 1) (.var 0))))

theorem translateTyped {Γ t a} (h : Typed Γ t a) (readCode : Nat) (service : Term)
    (hs : Typed [] service (.arr .nat (M .nat))) :
    Typed (Γ.map V) (translate readCode service t) (M (V a)) := by
  induction h with
  | var lookup pf =>
    apply retTyped
    apply Typed.var
    · rw [List.getElem?_map,lookup]; rfl
    · exact V_pf pf
  | num => exact retTyped .num
  | lam pf _ ih =>
    exact retTyped (.lam (V_pf pf) ih)
  | @app Γ a b f x hf hx ihf ihx =>
    have pa := V_pf hx.parameterFree
    have pb := V_pf hf.parameterFree.2
    have pf : (Ty.arr (V a) (M (V b))).parameterFree := ⟨pa,M_pf pb⟩
    exact bindTyped pf pb ihf
      (bindTyped pa pb (ihx.weakenTerm _) (.app (.var rfl pf) (.var rfl pa)))
  | @gen Γ a t hc ht ih =>
    apply retTyped
    apply Typed.gen (M_closed (V_closed hc))
    simpa only [List.map_map,Function.comp_def,V_rename] using ih
  | @spec Γ a b t pa pr ht ih =>
    have pp := V_pf ht.parameterFree
    have pa' := V_pf pa
    have pr' := V_pf pr
    apply bindTyped pp pr' ih
    have e := V_instantiate a b
    rw [e,← M_instantiate]
    apply Typed.spec pa'
    · rw [M_instantiate,← e]; exact M_pf pr'
    · exact .var rfl pp
  | draw => exact retTyped .draw
  | @recur Γ a n z s hn hz hs' ihn ihz ihs =>
    have ha := V_pf hz.parameterFree
    have sp : (stepTy (V a)).parameterFree := ⟨True.intro,M_pf ⟨ha,M_pf ha⟩⟩
    apply bindTyped (A := Ty.nat) (B := V a) True.intro ha ihn
    apply bindTyped ha ha (ihz.weakenTerm _)
    apply bindTyped sp ha (ihs.weakenTerm _ |>.weakenTerm _)
    exact .recur (.var rfl True.intro) (retTyped (.var rfl ha)) (loopStepTyped _ _ ha)
  | prim ht hu iht ihu =>
    apply bindTyped (A := Ty.nat) (B := Ty.nat) True.intro True.intro iht
    apply bindTyped (A := Ty.nat) (B := Ty.nat) True.intro True.intro (ihu.weakenTerm _)
    split
    · exact .app (hs.closedInContext _) (.var rfl True.intro)
    · exact retTyped (.prim (.var rfl True.intro) (.var rfl True.intro))

#print axioms loopStepTyped
#print axioms translateTyped

end ParameterFreeReaders.CPS

